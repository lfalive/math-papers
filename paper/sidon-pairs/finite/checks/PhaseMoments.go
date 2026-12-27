package main

import (
	"encoding/binary"
	"os"
	"sync"
)

const N = 1 << 19

type Record [6]int64

func main() {
	if len(os.Args) != 2 {
		panic("provide one new output filename")
	}
	var comp [2 * N]bool
	var l []int
	for p := 2; p < 2*N; p++ {
		if comp[p] {
			continue
		}
		for i := p * p; i < 2*N; i += p {
			comp[i] = true
		}
		if p > 3 && p < N/2 {
			l = append(l, p)
		}
	}
	a := make([]Record, N/2)
	var g sync.WaitGroup
	for w := 0; w < 5; w++ {
		g.Add(1)
		go func(w int) {
			defer g.Done()
			for r := w; r < N/2; r += 5 {
				i := 2*r + N
				if i%3 == 0 {
					continue
				}
				var h Record
				for _, x := range l {
					y := i - x
					if comp[y] {
						continue
					}
					for _, z := range [2]int{x, y} {
						j := (z / 2 % 2) * 3
						d := int64(z - i/2)
						h[j]++
						h[j+1] += d
						h[j+2] += d * d
					}
				}
				a[r] = h
			}
		}(w)
	}
	g.Wait()
	f, e := os.OpenFile(os.Args[1], os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if e != nil {
		panic(e)
	}
	if e = binary.Write(f, binary.LittleEndian, a); e != nil {
		panic(e)
	}
	if e = f.Close(); e != nil {
		panic(e)
	}
}
