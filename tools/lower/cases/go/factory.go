package cases

// host: Wallet
type Wallet struct {
	n      int32
	frozen bool
}

func NewWallet() *Wallet { return &Wallet{n: 30} }

// expect: init proved
func (w *Wallet) Take() {}

// host: WrongWallet
type WrongWallet struct {
	n      int32
	frozen bool
}

func NewWrongWallet() *WrongWallet { return &WrongWallet{n: 31} } // here

// expect: init wrong update
func (w *WrongWallet) Take() {}

// host: NilWallet
type NilWallet struct {
	n      int32
	frozen bool
}

func NewNilWallet() *NilWallet { return nil }

// expect: init unsupported fresh receiver
func (w *NilWallet) Take() {}
