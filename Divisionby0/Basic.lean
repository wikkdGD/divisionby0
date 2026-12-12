import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

open Classical

inductive ForbNum where
  | num    : ℝ → ForbNum
  | inf    : ForbNum
  | xi     : ℝ → ForbNum
  | inv_xi : ℝ → ForbNum

notation "Ξ(" x ")"   => ForbNum.xi x
notation "Ξ⁻¹(" x ")" => ForbNum.inv_xi x

open ForbNum

noncomputable def ForbNum.div : ForbNum → ForbNum → ForbNum
  | num x, num y =>
      if y = 0 then Ξ(x)
      else if x = 0 then (if y = 1 then num 0 else Ξ⁻¹(y))
      else num (x / y)
  | Ξ(x), num y =>
      if x ≠ 0 ∧ y = 0 then Ξ(x)
      else if x = 0 ∧ y ≠ 0 then Ξ(0)
      else if x = 0 ∧ y = 0 then Ξ(1)
      else Ξ(x / y)
  | num x, Ξ(y) => if (x = 0 ∧ y = 0) ∨ y = 1 then num 0 else Ξ⁻¹(y)
  | Ξ(x), Ξ(y) => num (x / y)
  | Ξ⁻¹(x), Ξ(y) => Ξ⁻¹(x * y)
  | Ξ(x), Ξ⁻¹(y) => Ξ(x * y)
  | Ξ⁻¹(x), num y =>
      if y = 0 ∧ x ≠ 0 then num (1 / x)
      else if x = 0 ∧ y ≠ 0 then Ξ⁻¹(0)
      else if x = 0 ∧ y = 0 then Ξ(1)
      else Ξ⁻¹(x * y)
  | num x, Ξ⁻¹(y) =>
      if x = 0 then num y
      else if y = 0 ∧ x ≠ 0 then Ξ(0)
      else if y = 0 ∧ x = 0 then num 0
      else Ξ(x * y)
  | Ξ⁻¹(x), Ξ⁻¹(y) => num (y / x)
  | _, _ => inf

noncomputable instance : Div ForbNum where
  div := ForbNum.div

noncomputable def ForbNum.mul : ForbNum → ForbNum → ForbNum
  | Ξ(x), num y => if y = 0 then num x else Ξ(x * y)
  | num y, Ξ(x) => if y = 0 then num x else Ξ(y * x)
  | Ξ⁻¹(x), Ξ(y) => num (y / x)
  | Ξ(x), Ξ⁻¹(y) => num (x / y)
  | Ξ⁻¹(x), Ξ⁻¹(y) => Ξ⁻¹(x * y)
  | num x, num y => num (x * y)
  | _, _ => inf

noncomputable instance : Mul ForbNum where
  mul := ForbNum.mul

noncomputable def ForbNum.add : ForbNum → ForbNum → ForbNum
  | num x, num y => num (x + y)
  | Ξ(x), Ξ(y) => Ξ(x + y)
  | Ξ(x), num _ => Ξ(x)
  | num _, Ξ(x) => Ξ(x)
  | Ξ⁻¹(_), num y => num y
  | num x, Ξ⁻¹(_) => num x
  | Ξ⁻¹(_), Ξ(y) => Ξ(y)
  | Ξ(x), Ξ⁻¹(_) => Ξ(x)
  | Ξ⁻¹(x), Ξ⁻¹(y) =>
      if x = 0 ∧ y = 0 then Ξ⁻¹(0)
      else if x = 0 ∨ y = 0 then Ξ⁻¹(0)
      else Ξ⁻¹(x * y)
  | _, _ => inf

noncomputable instance : Add ForbNum where
  add := ForbNum.add

noncomputable def ForbNum.sub : ForbNum → ForbNum → ForbNum
  | num x, num y => num (x - y)
  | Ξ(x), Ξ(y) => Ξ(x - y)
  | Ξ(x), num _ => Ξ(x)
  | num _, Ξ(x) => Ξ(-x)
  | Ξ⁻¹(_), num y => num (-y)
  | num x, Ξ⁻¹(_) => num x
  | Ξ⁻¹(_), Ξ(y) => Ξ(-y)
  | Ξ(x), Ξ⁻¹(_) => Ξ(x)
  | Ξ⁻¹(x), Ξ⁻¹(y) =>
      if x = 0 ∧ y = 0 then Ξ⁻¹(0)
      else if x = 0 ∨ y = 0 then Ξ⁻¹(0)
      else if x = y then Ξ⁻¹(x)
      else Ξ⁻¹(x * y)
  | _, _ => inf

noncomputable instance : Sub ForbNum where
  sub := ForbNum.sub

noncomputable def ForbNum.pow : ForbNum → ForbNum → ForbNum
  | a, num y =>
      if y = 0 then num 1
      else match a with
      | num x => if x = 0 then (if y < 0 then Ξ(1) else num 0) else num (Real.rpow x y)
      | Ξ(x) => if y < 0 then Ξ⁻¹(Real.rpow x (-y)) else Ξ(Real.rpow x y)
      | Ξ⁻¹(x) => if y < 0 then Ξ(Real.rpow x (-y)) else Ξ⁻¹(Real.rpow x y)
      | _ => inf
  | num x, Ξ(y) =>
      if y < 0 then Ξ⁻¹(Real.rpow x (-y) - 1)
      else if x = 1 then num (Real.exp y)
      else Ξ(Real.rpow x (y) - 1)
  | num _, Ξ⁻¹(_) => num 1
  | Ξ(x), Ξ(y) => if y = 1 ∨ y = 0 then num (1 - x) else inf
  | Ξ⁻¹(x), Ξ(y) =>
      if y = 1 then num (-1 / (x - 1))
      else if y = 0 then num (x - 1)
      else inf
  | Ξ(_), Ξ⁻¹(y) =>
      if y = 1 ∨ y = 0 then num 1
      else inf
  | _, _ => inf

noncomputable instance : HPow ForbNum ForbNum ForbNum where
  hPow := ForbNum.pow

noncomputable def eqMath : ForbNum → ForbNum → Prop
  | Ξ⁻¹(x), num y => if x = 1 ∧ y = 0 then True else False
  | num y, Ξ⁻¹(x) => if x = 0 ∧ y = 1 then True else False
  | a, b => a = b

infix:50 " ≈ " => eqMath

-- === theorems ===

theorem xi_inf (x : ℝ) : Ξ(x) ≠ inf := by
  intro h
  cases h

theorem xi_not_real (x y : ℝ) : Ξ(x) ≠ num y := by
  intro h
  cases h

theorem xi_div_0 (x : ℝ) : (num x) / (num 0) = Ξ(x) := by
  simp [HDiv.hDiv, Div.div, ForbNum.div]

theorem xi_mul_zero (x : ℝ) : Ξ(x) * (num 0) = num x := by
  simp [HMul.hMul, Mul.mul, ForbNum.mul]

theorem xi_zero_mul_zero : Ξ(0) * (num 0) = num 0 := by
  simp [HMul.hMul, Mul.mul, ForbNum.mul]

theorem inv_xi_div_inv_xi (x y : ℝ) : Ξ⁻¹(x) / Ξ⁻¹(y) = num (y / x) := by
  simp [HDiv.hDiv, Div.div, ForbNum.div]

example : (num 1) ^ Ξ(5) = num (Real.exp 5) := by
  change ForbNum.pow (num 1) (Ξ(5)) = num (Real.exp 5)
  unfold ForbNum.pow
  norm_num

--i dont know what examples should i put 😭
