inductive ForbNum where
  | num    : Int → ForbNum
  | inf    : ForbNum
  | xi     : Int → ForbNum
  | inv_xi : Int → ForbNum
  deriving DecidableEq

open ForbNum

notation "Ξ(" x ")"   => ForbNum.xi x
notation "Ξ⁻¹(" x ")" => ForbNum.inv_xi x

instance : Repr ForbNum where
  reprPrec
    | num x,   _ => repr x
    | inf,     _ => "∞"
    | Ξ(x),    _ => s!"Ξ({x})"
    | Ξ⁻¹(x),  _ => s!"Ξ⁻¹({x})"

def ForbNum.div : ForbNum → ForbNum → ForbNum
  | num x, num 0 => Ξ(x)
  | num 0, num x => if x = 1 then num 0 else Ξ⁻¹(x)
  | Ξ(x), num y =>
      if x ≠ 0 && y == 0 then Ξ(x)
      else if x == 0 && y ≠ 0 then Ξ(0)
      else if x == 0 && y == 0 then Ξ(1)
      else Ξ(x/y)
  | num x, Ξ(y) => if (x == 0 && y == 0) || y == 1 then num 0 else Ξ⁻¹(y)
  | Ξ(x), Ξ(y) => num (x / y)
  | Ξ⁻¹(x), Ξ(y) => Ξ⁻¹(x * y)
  | Ξ(x), Ξ⁻¹(y) => Ξ(x * y)
  | Ξ⁻¹(x), num y =>
      if y == 0 && x ≠ 0 then num (1 / x)
      else if x == 0 && y ≠ 0 then Ξ(0)
      else if x == 0 && y == 0 then Ξ(1)
      else Ξ⁻¹(x * y)
  | num x, Ξ⁻¹(y) =>
      if x == 0 then num y
      else if y == 0 then Ξ(0)
      else Ξ(x * y)
  | Ξ⁻¹(x), Ξ⁻¹(y) => num (y / x)
  | num x, num y => num (x / y)
  | _,     _     => inf

instance : Div ForbNum where
  div := ForbNum.div

def ForbNum.mul : ForbNum → ForbNum → ForbNum
  | Ξ(x),  num 0 => num x
  | num 0, Ξ(x)  => num x
  | Ξ(x),  num y => Ξ(x * y)
  | num y, Ξ(x)  => Ξ(y * x)
  | Ξ⁻¹(x), Ξ(y) => num (y / x)
  | Ξ(x), Ξ⁻¹(y) => num (x / y)
  | Ξ⁻¹(x), Ξ⁻¹(y) => Ξ⁻¹(x * y)
  | num x, num y => num (x * y)
  | _,     _     => inf

instance : Mul ForbNum where
  mul := ForbNum.mul

def ForbNum.add : ForbNum → ForbNum → ForbNum
  | num x, num y => num (x + y)
  | Ξ(x),  Ξ(y)  => Ξ(x + y)
  | Ξ(x),  num _ => Ξ(x)
  | num _, Ξ(x)  => Ξ(x)
  | Ξ⁻¹(_), num y => num y
  | num x, Ξ⁻¹(_) => num x
  | Ξ⁻¹(_), Ξ(y) => Ξ(y)
  | Ξ(x), Ξ⁻¹(_) => Ξ(x)
  | Ξ⁻¹(x), Ξ⁻¹(y) =>
      if x == 0 && y == 0 then Ξ(0)
      else if x == 0 || y == 0 then Ξ(0)
      else Ξ⁻¹(x * y)
  | _,     _     => inf

instance : Add ForbNum where
  add := ForbNum.add

def ForbNum.sub : ForbNum → ForbNum → ForbNum
  | num x,  num y  => num (x - y)
  | Ξ(x),   Ξ(y)   => Ξ(x - y)
  | Ξ(x),   num _  => Ξ(x)
  | num _,  Ξ(x)   => Ξ(-x)
  | Ξ⁻¹(_), num y  => num (-y)
  | num x,  Ξ⁻¹(_) => num x
  | Ξ⁻¹(_), Ξ(y)   => Ξ(-y)
  | Ξ(x),   Ξ⁻¹(_) => Ξ(x)
  | Ξ⁻¹(x), Ξ⁻¹(y) =>
      if x == 0 && y == 0 then Ξ(0)
      else if x = 0 || y = 0 then Ξ(0)
      else if x = y then Ξ⁻¹(x)
      else Ξ⁻¹(x * y)
  | _,      _      => inf

instance : Sub ForbNum where
  sub := ForbNum.sub


def ForbNum.pow : ForbNum → ForbNum → ForbNum
  | _,      num 0  => num 1
  | num 0,  num y  => if y < 0 then Ξ(1) else num 0
  | num x,  Ξ(y)   =>
      if y == 1 then Ξ(x - 1)           -- used taylor series for that
      else if y == 0 then (if x == 1 then num 0 else Ξ(0))
      else inf
  | num x,  Ξ⁻¹(y) =>
      if y == 1 then num (1)
      else if y == 0 then (if x == 1 then num 0 else Ξ(0))
      else inf
  | Ξ(x),   num y  =>
      if y < 0 then Ξ⁻¹(x ^ y.natAbs)
      else if y == 0 then num 1
      else Ξ(x ^ y.toNat)
  | Ξ⁻¹(x), num y  =>
      if y < 0 then Ξ(x ^ y.natAbs)
      else if y == 0 then num 1
      else Ξ⁻¹(x ^ y.toNat)
  | Ξ(x),   Ξ(y) => if y == 1 || y == 0 then num (1 - x) else inf                 -- used taylor series for that
  | Ξ⁻¹(x), Ξ(y) =>
      if y == 1 then num (-1 / (x - 1))
      else if y == 0 then num (x - 1)
      else inf
  | Ξ(_), Ξ⁻¹(y) =>
      if y == 1 || y == 0 then num (1)
      else inf
  | num x,  num y => num (x ^ (y).natAbs)
  | _,      _      => inf

instance : HPow ForbNum ForbNum ForbNum where
  hPow := ForbNum.pow

def eqMath : ForbNum → ForbNum → Prop
  | Ξ⁻¹(x), num 0 => if x == 1 then True else False   --because Ξ⁻¹(x) is some value, when multiplied by Ξ(x) returning 1, Ξ⁻¹(1) * Ξ(1) = 1, and Ξ(1) * 0 = 1, therefore Ξ⁻¹(1) = 0
  | num 0, Ξ⁻¹(x) => if x == 1 then True else False
  | a,      b     => a = b

infix:50 " ≈ " => eqMath

-- === theorems ===

theorem xi_div_0 (x : Int) : (num x) / (num 0) = Ξ(x) := by
  rfl

theorem xi_inf (x : Int) : Ξ(x) ≠ inf := by
  intro h
  cases h

theorem xi_not_real (x y : Int) : Ξ(x) ≠ num y := by
  intro h
  cases h

theorem xi_mul_zero (x : Int) : Ξ(x) * (num 0) = num x := by
  rfl

theorem xi_zero_mul_zero : Ξ(0) * (num 0) = num 0 := by
  rfl

theorem xi_mul_non_zero (x y : Int) (hy : y ≠ 0) : Ξ(x) * (num y) = Ξ(x * y) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n => rfl
  | negSucc n => rfl

theorem inv_xi_ne_zero : num 1 / Ξ(1) = num 0 := by
  rfl

theorem inv_xi_0 : Ξ⁻¹(1) ≈ num 0 := trivial

#eval Ξ(0) * num 0
#eval Ξ(5) - Ξ(5)
#eval Ξ(3) ^ num (-4)
#eval num 0 ^ num (-3)
#eval num 0 ^ Ξ(1)
#eval Ξ(3) ^ Ξ(1)
#eval Ξ⁻¹(3) * Ξ⁻¹(5)
#eval num (5) + Ξ⁻¹(1)
