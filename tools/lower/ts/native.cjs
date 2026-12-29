// Gives TypeScript 7.1 and newer the parts of the interface of version 6 that
// lower.cjs uses. The compiler is a program of its own there, and the package
// talks to it.
"use strict";

const fs = require("node:fs");
const path = require("node:path");
const { pathToFileURL } = require("node:url");

/** `require` is that of the project, and `version` is that of its compiler. */
module.exports = async function native(require, version) {
  const load = (name) => {
    let file;
    try {
      file = require.resolve(name);
    } catch {
      throw new Error(`TypeScript ${version} has no compiler API for JavaScript. Use version 5, 6, or 7.1 or newer`);
    }
    // Older versions of Node cannot `require` these modules.
    return import(pathToFileURL(file));
  };
  const [sync, ast] = [await load("typescript/sync"), await load("typescript/ast")];
  const { SyntaxKind } = ast;
  let api;
  const start = () => (api ??= new sync.API());
  // Paths on Windows, as the compiler writes them.
  const slashes = (file) => file.replaceAll(path.sep, "/");

  const createProgram = (names, options) => {
    const program = start().createProgram(names.map(slashes), options);
    return {
      getTypeChecker: () => program.getProject().checker,
      getSourceFile: (file) => program.getSourceFile(slashes(file)),
      getSourceFiles: () => program.getSourceFileNames().map((name) => program.getSourceFile(name)),
      getSyntacticDiagnostics: (file) => program.getSyntacticDiagnostics(file.fileName),
      getSemanticDiagnostics: (file) => program.getSemanticDiagnostics(file.fileName),
    };
  };

  return {
    ...ast,
    ...sync,
    version,
    createProgram,
    /** Node only ends once the compiler does. */
    close: () => api?.close(),
    sys: { fileExists: (file) => fs.statSync(file, { throwIfNoEntry: false })?.isFile() ?? false },
    findConfigFile(from, exists) {
      for (let dir = path.resolve(from); ; dir = path.dirname(dir)) {
        const file = path.join(dir, "tsconfig.json");
        if (exists(file)) return file;
        if (dir === path.dirname(dir)) return undefined;
      }
    },
    readConfigFile: (file) => start().readConfigFile(slashes(file)),
    parseJsonConfigFileContent: (json, _host, _dir, _options, file) =>
      start().parseJsonConfigFileContent(json, { configFileName: slashes(file) }),
    forEachChild: (node, visit) => node.forEachChild(visit),
    getDecorators: (node) => node.modifiers?.filter(ast.isDecorator),
    isAccessor: ast.isAccessorDeclaration,
    isClassLike: ast.isClassLikeDeclaration,
    isParameter: ast.isParameterDeclaration,
    isTypeAssertionExpression: ast.isTypeAssertion,
    isStringLiteralLike: (node) =>
      node.kind === SyntaxKind.StringLiteral || node.kind === SyntaxKind.NoSubstitutionTemplateLiteral,
    isAssignmentExpression: (node) =>
      ast.isBinaryExpression(node) &&
      ast.isAssignmentOperator(node.operatorToken.kind) &&
      ast.isLeftHandSideExpression(node.left),
  };
};
