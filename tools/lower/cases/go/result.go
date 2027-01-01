package cases

// host: Meter
type Meter struct{ n int32 }

// expect: proved
func (m *Meter) Read() int32 {
	m.n = 4
	return m.n
}

// expect: wrong result
func (m *Meter) Wrong() int32 {
	m.n = 4
	return 5 // here
}
