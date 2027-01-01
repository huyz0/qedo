package cases

// host: Slots
type Slots struct {
	amounts [2]int32
	counts  map[int32]int32
}

// expect: proved exclusively owned
func (s *Slots) Transfer() {
	s.counts[1] = s.amounts[0]
	s.amounts[1] = s.counts[0]
}

// expect: wrong update
func (s *Slots) Wrong() {
	s.counts[1] = s.amounts[1]
	s.amounts[1] = s.counts[0] // here
}

// expect: unsupported constant index
func (s *Slots) Dynamic(i int) {
	s.amounts[i] = 0
}

// expect: unsupported bounded layout
func (s *Slots) DynamicMap(i int32) {
	s.counts[i] = 0
}
