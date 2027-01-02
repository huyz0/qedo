"""Reviewed TLC configurations, keyed by full path below specifications without .cfg."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Case:
    required: tuple[str, ...]
    module: str = ""  # When the sibling module and configuration have different names.
    failure: tuple[str, str] | None = None  # Qedo property and TLC diagnostic.


CASES = {
    'Chameneos/Chameneos': Case(('SumMet', 'TypeOK')),
    'CigaretteSmokers/CigaretteSmokers': Case(('AtMostOne', 'OffersAssumption', 'TypeOK')),
    'CoffeeCan/CoffeeCan100Beans': Case(
        ('EventuallyTerminates', 'LoopInvariant', 'MaxBeanFact', 'MonotonicDecrease', 'TerminationHypothesis', 'TypeInvariant'),
        module='CoffeeCan',
    ),
    'DieHard/DieHard': Case(
        ('NotSolved', 'TypeOK'),
        failure=('NotSolved', 'Invariant NotSolved is violated'),
    ),
    'DieHard/MCDieHarder': Case(
        ('NotSolved', 'TypeOK'),
        failure=('NotSolved', 'Invariant NotSolved is violated'),
    ),
    'DiningPhilosophers/DiningPhilosophers': Case(('NoDeadlock', 'NoLivelock', 'NoStarvation', 'TypeOK')),
    'DiningPhilosophers/DiningPhilosophersPCal': Case(('ExclusiveAccess', 'NobodyStarves', 'TypeOK')),
    'LeastCircularSubstring/MCLeastCircularSubstringSmall': Case(
        ('Correctness', 'TypeInvariant'),
        module='MCLeastCircularSubstring',
    ),
    'Majority/MCMajority': Case(('Correct', 'Inv', 'TypeOK')),
    'MissionariesAndCannibals/MissionariesAndCannibals': Case(
        ('Solution', 'TypeOK'),
        failure=('Solution', 'Invariant Solution is violated'),
    ),
    'Moving_Cat_Puzzle/CatEvenBoxes': Case(('TypeOK', 'Victory'), module='Cat'),
    'Moving_Cat_Puzzle/CatOddBoxes': Case(('TypeOK', 'Victory'), module='Cat'),
    'MultiCarElevator/ElevatorSafetySmall': Case(
        ('FloorCountIsPositive', 'SafetyInvariant', 'TypeInvariant'),
        module='Elevator',
    ),
    'N-Queens/Queens.toolbox/FourQueens/MC': Case(
        ('NoSolutions', 'inv_129269484700018000', 'inv_129269484701019000'),
        failure=('NoSolutions', 'Invariant NoSolutions is violated'),
    ),
    'N-Queens/QueensPluscal.toolbox/FourQueens/MC': Case(
        ('NoSolutions', 'Termination', 'inv_129269506135535000', 'inv_129269506136536000'),
        failure=('NoSolutions', 'Invariant NoSolutions is violated'),
    ),
    'Prisoners/Prisoners': Case(('CountInvariant', 'Liveness', 'Safety', 'TypeOK')),
    'Prisoners_Single_Switch/Prisoner': Case(('Terminating', 'TypeOK', 'VictoryOK')),
    'Prisoners_Single_Switch/PrisonerLightUnknown': Case(
        ('Terminating', 'TypeOK', 'VictoryOK'),
        module='Prisoner',
    ),
    'Prisoners_Single_Switch/PrisonerSolo': Case(('Terminating', 'TypeOK', 'VictoryOK'), module='Prisoner'),
    'Prisoners_Single_Switch/PrisonerSoloLightUnknown': Case(
        ('Terminating', 'TypeOK', 'VictoryOK'),
        module='Prisoner',
    ),
    'ReadersWriters/MC': Case(('Liveness', 'Liveness 2', 'Liveness 3', 'Liveness 4', 'Safety', 'TypeOK')),
    'SlidingPuzzles/SlidingPuzzles': Case(
        ('KlotskiGoal', 'TypeOK'),
        failure=('KlotskiGoal', 'Invariant KlotskiGoal is violated'),
    ),
    'SpanningTree/SpanTree': Case(('Liveness', 'Safety', 'TypeOK')),
    'SpanningTree/SpanTreeTest4Nodes': Case(('Liveness', 'Safety', 'TypeOK'), module='SpanTreeTest'),
    'SpecificationRefinement/bad': Case(
        ('Refinement',),
        failure=('Refinement', 'Action property line 28, col 17 to line 28, col 29 of module abstract is violated'),
    ),
    'SpecificationRefinement/good': Case(('Refinement', 'RefinesBad')),
    'SpecifyingSystems/AsynchronousInterface/AsynchInterface': Case(('TypeInvariant',)),
    'SpecifyingSystems/AsynchronousInterface/Channel': Case(('TypeInvariant',)),
    'SpecifyingSystems/CachingMemory/MCInternalMemory': Case(('TypeInvariant',)),
    'SpecifyingSystems/CachingMemory/MCWriteThroughCache': Case(
        ('Coherence', 'LM_Inner_IInit', 'LM_Inner_ISpec', 'LM_Inner_TypeInvariant', 'TypeInvariant'),
    ),
    'SpecifyingSystems/HourClock/HourClock': Case(('HCini',)),
    'SpecifyingSystems/HourClock/HourClock2': Case(('HC2', 'HCini')),
    'SpecifyingSystems/Liveness/LiveHourClock': Case(('AllTimes', 'AlwaysTick', 'TypeInvariance')),
    'SpecifyingSystems/Liveness/MCLiveInternalMemory': Case(('Liveness', 'Liveness 2', 'LivenessProperty')),
    'SpecifyingSystems/Liveness/MCLiveWriteThroughCache': Case(
        ('LM_Inner_IInit', 'LM_Inner_LISpec', 'LM_Inner_LISpec 2', 'LM_Inner_Liveness', 'LM_Inner_Liveness 2'),
    ),
    'SpecifyingSystems/RealTime/MCRealTimeHourClock': Case(
        ('ErrorTemporal',),
        failure=('ErrorTemporal', 'Temporal properties were violated'),
    ),
    'SpecifyingSystems/SimpleMath/SimpleMath': Case(
        ('assumption', 'assumption 2', 'assumption 3', 'assumption 4', 'assumption 5', 'assumption 6', 'assumption 7', 'assumption 8'),
    ),
    'SpecifyingSystems/TLC/ABCorrectness': Case(('TypeInv',)),
    'StaleViewShrink/StaleShrink': Case(('Progress', 'Safety', 'TypeOK')),
    'StaleViewShrink/StaleShrinkV3Cascade': Case(
        ('Progress', 'Safety', 'TypeOK'),
        module='StaleShrink',
        failure=('Safety', 'Invariant Safety is violated'),
    ),
    'StaleViewShrink/StaleShrinkV6TooShort': Case(
        ('Progress', 'Safety', 'TypeOK'),
        module='StaleShrink',
        failure=('Safety', 'Invariant Safety is violated'),
    ),
    'StaleViewShrink/StaleShrinkV6Wait2x': Case(('Progress', 'Safety', 'TypeOK'), module='StaleShrink'),
    'TransitiveClosure/TransitiveClosure': Case(('assumption', 'assumption 2')),
    'acp/ACP_NB_TLC': Case(('AC1', 'AC2', 'AC3_1', 'AC3_2', 'AC4_alt', 'AC5')),
    'acp/ACP_NB_WRONG_TLC': Case(('AC1',), failure=('AC1', 'Invariant AC1 is violated')),
    'allocator/AllocatorRefinement': Case(
        ('SchedulingAllocatorAssumptions', 'Simple!Init', 'SimpleAllocator', 'SimpleAllocator 2', 'SimpleAllocator 3'),
    ),
    'allocator/SchedulingAllocator': Case(
        ('AllocatorInvariant', 'ClientsWillObtain', 'ClientsWillReturn', 'InfOftenSatisfied', 'ResourceMutex', 'SchedulingAllocatorAssumptions', 'TypeInvariant'),
    ),
    'allocator/SimpleAllocator': Case(
        ('ClientsWillObtain', 'ClientsWillReturn', 'InfOftenSatisfied', 'ResourceMutex', 'TypeInvariant'),
    ),
    'barriers/Barrier': Case(('BarrierProperty', 'TypeOK')),
    'btree/kvstore': Case(('TypeOK',)),
    'byihive/VoucherCancel': Case(('VTPConsistent', 'VTPTypeOK')),
    'byihive/VoucherIssue': Case(('VInit', 'VSpec', 'VTPConsistent', 'VTPTypeOK')),
    'byihive/VoucherLifeCycle': Case(('VConsistent', 'VTypeOK')),
    'byihive/VoucherRedeem': Case(('VTPConsistent', 'VTPTypeOK')),
    'byihive/VoucherTransfer': Case(('VTPConsistent', 'VTPTypeOK')),
    'chang_roberts/MCChangRoberts': Case(('Correctness', 'Liveness', 'TypeOK')),
    'dag-consensus/BlockDagTest': Case(
        ('TestLeaderVertice', 'TestLinearize', 'TestNodeRound', 'TestOrderSetPermutation', 'TestPreviousLeader1', 'TestPreviousLeader2', 'TestPreviousLeaderBase'),
    ),
    'ewd840/SyncTerminationDetection': Case(('Liveness', 'NAssumption', 'Quiescence', 'TDCorrect', 'TypeOK')),
    'glowingRaccoon/clean': Case(
        ('TypeOK', 'preservationInvariant', 'preservationProperty', 'primerPositive'),
    ),
    'glowingRaccoon/product': Case(
        ('TypeOK', 'stagesInstance!Init', 'stagesInstance!cleanInstance!primerDepleted', 'stagesSpec', 'stagesSpec 2', 'stagesSpec 3', 'stagesSpec 4', 'stagesSpec 5', 'thirdCycleProduct'),
    ),
    'glowingRaccoon/stages': Case(
        ('TypeOK', 'cleanInstance!Init', 'cleanInstance!primerDepleted', 'cleanSpec'),
    ),
    'nbacc_ray97/nbacc_ray97': Case(('TypeOK',)),
    'nbacg_guer01/nbacg_guer01': Case(
        ('AbortValidityLtl', 'AgrrLtl', 'CommitValidityLtl', 'TerminationLtl', 'TypeOK'),
    ),
    'spanning/MC_spanning': Case(
        ('NoPrntFact', 'SntMsg', 'TypeOK'),
        failure=('TypeOK', 'Invariant TypeOK is violated'),
    ),
    'tower_of_hanoi/Hanoi.toolbox/Model_1/MC': Case(
        ('NotSolved',),
        failure=('NotSolved', 'Invariant NotSolved is violated'),
    ),
    'transaction_commit/2PCwithBTM': Case(('Consistency', 'TypeOK')),
    'transaction_commit/TCommit': Case(('TCConsistent', 'TCTypeOK')),
    'transaction_commit/TwoPhase': Case(('TPTypeOK',)),
}

# Historical screening results for exact translations outside the gate.
# The current run does not execute these configurations.
EXCLUSIONS = {
    'CoffeeCan/CoffeeCan3000Beans': 'Qedo process aborted under the screening memory cap',
    'KeyValueStore/MCKVSSafetySmall': 'Qedo screening timeout',
    'MisraReachability/MCReachabilityTestAllGraphs': 'Qedo screening timeout',
    'MultiCarElevator/ElevatorLivenessLarge': 'Qedo screening timeout',
    'PaxosHowToWinATuringAward/MCPaxosSmall': 'Qedo screening timeout',
    'aba-asyn-byz/aba_asyn_byz': 'Qedo screening timeout',
    'allocator/AllocatorImplementation': 'Qedo screening timeout',
    'bcastByz/bcastByz': 'Qedo screening timeout',
    'bcastFolklore/bcastFolklore': 'Qedo screening timeout',
    'bosco/bosco': 'Qedo screening timeout',
    'byzpaxos/BPConProof': 'Qedo screening timeout',
    'byzpaxos/PConProof': 'Qedo screening timeout',
    'detector_chan96/EnvironmentController': 'Qedo screening timeout',
    'diskpaxos/MC_HDiskSynod': 'Qedo screening timeout',
    'MisraReachability/MCParReach': 'TLC screening timeout',
    'MisraReachability/MCReachable': 'TLC screening timeout',
    'MultiCarElevator/ElevatorLivenessMedium': 'TLC screening timeout',
    'CoffeeCan/CoffeeCan1000Beans': 'above 50,000 states',
    'GameOfLife/GameOfLife': 'above 50,000 states',
    'LeastCircularSubstring/MCLeastCircularSubstringMedium': 'above 50,000 states',
    'MultiCarElevator/ElevatorSafetyLarge': 'above 50,000 states',
    'MultiCarElevator/ElevatorSafetyMedium': 'above 50,000 states',
    'SlushProtocol/SlushLarge': 'above 50,000 states',
    'SlushProtocol/SlushMedium': 'above 50,000 states',
    'SlushProtocol/SlushSmall': 'above 50,000 states',
    'TeachingConcurrency/SimpleRegular': 'above 50,000 states',
    'btree/MCbtree': 'above 50,000 states',
    'c1cs/c1cs': 'above 50,000 states',
    'cf1s-folklore/cf1s_folklore': 'above 50,000 states',
    'dijkstra-mutex/DijkstraMutex.toolbox/LSpec-model/MC': 'above 50,000 states',
    'dijkstra-mutex/DijkstraMutex.toolbox/Safety-4-processors/MC': 'above 50,000 states',
    'transaction_commit/PaxosCommit': 'above 50,000 states',
    'FlashProtocol/MCFlashWithMutexLive': 'matched on slower retry',
    'SingleLaneBridge/MC': 'matched on slower retry',
    'SDP_Verification/SDP_Attack_New_Solution_Spec/MC': 'missing TLC module Bitwise',
    'SDP_Verification/SDP_Attack_Spec/MC': 'missing TLC module Bitwise',
    'byzpaxos/Consensus': 'missing TLC module FiniteSetTheorems',
    'bcastByz/bcastByzNoBcast': 'missing TLC module Functions',
    'byzpaxos/VoteProof': 'missing TLC module NaturalsInduction',
    'locks_auxiliary_vars/LockHS': 'missing TLC module NaturalsInduction',
    'Bakery-Boulangerie/MCBakery': 'missing TLC module TLAPS',
    'LoopInvariance/MCBinarySearch': 'missing TLC module TLAPS',
    'LoopInvariance/MCQuicksort': 'missing TLC module TLAPS',
    'Paxos/MCConsensus': 'missing TLC module TLAPS',
    'PaxosHowToWinATuringAward/MCConsensus': 'missing TLC module TLAPS',
    'PaxosHowToWinATuringAward/MCPaxosTiny': 'missing TLC module TLAPS',
    'PaxosHowToWinATuringAward/MCVoting': 'missing TLC module TLAPS',
    'TeachingConcurrency/Simple': 'missing TLC module TLAPS',
    'TwoPhase/MCTwoPhase': 'missing TLC module TLAPS',
    'barriers/Barriers': 'missing TLC module TLAPS',
    'ewd840/EWD840': 'missing TLC module TLAPS',
    'locks_auxiliary_vars/Lock': 'missing TLC module TLAPS',
    'locks_auxiliary_vars/Peterson': 'missing TLC module TLAPS',
    'sums_even/MC_sums_even': 'missing TLC module TLAPS',
    'YoYo/MCYoYoNoPruning': 'missing TLC module UndirectedGraphs',
    'YoYo/MCYoYoPruning': 'missing TLC module UndirectedGraphs',
    'YoYo/YoYoAllGraphs': 'missing TLC module UndirectedGraphs',
    'SpecificationRefinement/abstract': 'no configured property or deadlock check',
    'acp/ACP_SB_TLC': 'no configured property or deadlock check',
    'SpanningTree/SpanTreeTest5Nodes': 'powerset exceeds Qedo limit',
}
