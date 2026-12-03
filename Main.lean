import Divisionby0

open ForbNum

def main : IO Unit := do
  IO.println s!"Ξ(0) * 0 = {repr (Ξ(0) * num 0)}"
  IO.println s!"Ξ(3) ^ Ξ(1) = {repr (Ξ(3) ^ Ξ(1))}"
