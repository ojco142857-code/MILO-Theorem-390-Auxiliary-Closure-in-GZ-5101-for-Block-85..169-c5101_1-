import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega
import Teorema390BloqueC5101

/-!
# Teorema #390 de MILO (`c5101_1`) — Motores estructurales y verificación

Objetivo Lake autocontenido para el Teorema #390 (`c5101_1`, Código #3, Bloque 3):
- Reexporta el extracto puro `c5101_1 : ∀ r : Fin 85, check5101Prop (85 + r.val)`.
- Certifica cuatro motores estructurales independientes:
  1. `geometria_norma_y_orden_425_h17_390`: primalidad de `5101`, normas unitarias de `h17_5101`
     y `h661_5101`, normalización `289 * h17_5101 = (161, -240)`, fase `h661_5101^2 = (4240, 3425)`
     y orden multiplicativo exacto `425 = 5^2 * 17` de `h17_5101`.
  2. `criterio_algebraico_universal_390`: caracterización exacta sobre todo primo impar `s`:
     `D = Dp ∨ D + Dp = 0 ↔ u = 0 ∨ v = 0` y consecuencia `(Z^2).2 = 0`.
  3. `exclusion_estricta_bloque_85_169_390`: puente estructural desde `c5101_1` para todo
     `85 ≤ m ≤ 169`: `¬ (D = Dp ∨ D + Dp = 0)`, `Z.1 ≠ 0`, `Z.2 ≠ 0` y `(Z^2).2 ≠ 0`.
  4. `testigos_frontera_y_necesidad_m0_390`: testigos exactos en `m = 85` (`D = 795, D' = 794`)
     y `m = 169` (`D = 4110, D' = 3738`), y necesidad de excluir `m = 0` / `m = 425` (`D + D' = 0`).
  5. `teorema_390_maestro`: conjunción certificada de `c5101_1` y sus cuatro motores.
-/

namespace MILO.CierreAmpliado_4080_661.Bloque3

/-- **Motor 1:** Geometría exacta en `ZMod 5101`: `5101` es primo, `h17_5101` y `h661_5101`
tienen norma `1`, `289 * h17_5101 = (161, -240)`, `h661_5101^2 = (4240, 3425)`, y el orden
multiplicativo exacto de `h17_5101` en `GZ 5101` es `425 = 5^2 * 17`. -/
theorem geometria_norma_y_orden_425_h17_390 :
    Nat.Prime 5101 ∧
    (h17_5101.1 * h17_5101.1 + h17_5101.2 * h17_5101.2 = (1 : ZMod 5101)) ∧
    (h661_5101.1 * h661_5101.1 + h661_5101.2 * h661_5101.2 = (1 : ZMod 5101)) ∧
    ((289 : ZMod 5101) * h17_5101.1 = (161 : ZMod 5101) ∧
     (289 : ZMod 5101) * h17_5101.2 = (-240 : ZMod 5101)) ∧
    (gp h661_5101 2 = ((4240 : ZMod 5101), (3425 : ZMod 5101)) ∧
     (4240 : ZMod 5101) ≠ 0 ∧ (3425 : ZMod 5101) ≠ 0) ∧
    (gp h17_5101 425 = ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     gp h17_5101 85 ≠ ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     gp h17_5101 25 ≠ ((1 : ZMod 5101), (0 : ZMod 5101))) := by
  refine ⟨by norm_num, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [h661_5101, gp, gpBinAux, gm]; decide
  · dsimp only [h17_5101, gp, gpBinAux, gm]; decide

/-- **Motor 2:** Criterio algebraico universal sobre cualquier primo impar `s` y fase
`fase2 = (x2, y2)` con `x2 ≠ 0, y2 ≠ 0`: `D = Dp ∨ D + Dp = 0 ↔ u = 0 ∨ v = 0`, y
en consecuencia `(Z^2).2 = 0` (`Z^2` real). -/
theorem criterio_algebraico_universal_390
    (s : ℕ) [Fact (Nat.Prime s)] (h2ne : (2 : ZMod s) ≠ 0)
    (u v x2 y2 : ZMod s) (hx2 : x2 ≠ 0) (hy2 : y2 ≠ 0) :
    let D := u * y2 + v * x2
    let Dp := -(u * y2) + v * x2
    ((D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0)) ∧
    ((D = Dp ∨ D + Dp = 0) ↔ (gm (u, v) (u, v)).2 = 0) := by
  intro D Dp
  have hiff : (D = Dp ∨ D + Dp = 0) ↔ (u = 0 ∨ v = 0) := by
    constructor
    · rintro (heq | hsum)
      · left
        have h1 : (2 : ZMod s) * (u * y2) = 0 := by
          have : D - Dp = 0 := sub_eq_zero.mpr heq
          linear_combination this
        have h2 : u * y2 = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
        exact (mul_eq_zero.mp h2).resolve_right hy2
      · right
        have h1 : (2 : ZMod s) * (v * x2) = 0 := by linear_combination hsum
        have h2 : v * x2 = 0 := (mul_eq_zero.mp h1).resolve_left h2ne
        exact (mul_eq_zero.mp h2).resolve_right hx2
    · rintro (hu | hv)
      · left; simp [D, Dp, hu]
      · right; simp [D, Dp, hv]
  refine ⟨hiff, ?_⟩
  rw [hiff]
  constructor
  · rintro (hu | hv)
    · simp [gm, hu]
    · simp [gm, hv]
  · intro h2uv
    have h2prod : (2 : ZMod s) * (u * v) = 0 := by
      dsimp [gm] at h2uv
      linear_combination h2uv
    have huv : u * v = 0 := (mul_eq_zero.mp h2prod).resolve_left h2ne
    exact mul_eq_zero.mp huv

/-- **Motor 3:** Puente estructural completo desde el Teorema #390 (`c5101_1`):
para todo `m` en el bloque `85 ≤ m ≤ 169`, `Z = h17_5101^m` satisface
`¬ (D = Dp ∨ D + Dp = 0)`, `Z.1 ≠ 0`, `Z.2 ≠ 0` y `(Z^2).2 ≠ 0`. -/
theorem exclusion_estricta_bloque_85_169_390 (m : ℕ) (hlo : 85 ≤ m) (hhi : m ≤ 169) :
    let Z := gp h17_5101 m
    let D := Z.1 * (3425 : ZMod 5101) + Z.2 * (4240 : ZMod 5101)
    let Dp := -(Z.1 * (3425 : ZMod 5101)) + Z.2 * (4240 : ZMod 5101)
    ¬ (D = Dp ∨ D + Dp = 0) ∧ Z.1 ≠ 0 ∧ Z.2 ≠ 0 ∧ (gm Z Z).2 ≠ 0 := by
  have h2ne : (2 : ZMod 5101) ≠ 0 := by decide
  have hx2 : (4240 : ZMod 5101) ≠ 0 := by decide
  have hy2 : (3425 : ZMod 5101) ≠ 0 := by decide
  have : Fact (Nat.Prime 5101) := ⟨by norm_num⟩
  have hnot : ¬ ((gp h17_5101 m).1 * (3425 : ZMod 5101) + (gp h17_5101 m).2 * (4240 : ZMod 5101) =
      -((gp h17_5101 m).1 * (3425 : ZMod 5101)) + (gp h17_5101 m).2 * (4240 : ZMod 5101) ∨
      ((gp h17_5101 m).1 * (3425 : ZMod 5101) + (gp h17_5101 m).2 * (4240 : ZMod 5101)) +
      (-((gp h17_5101 m).1 * (3425 : ZMod 5101)) + (gp h17_5101 m).2 * (4240 : ZMod 5101)) = 0) := by
    intro h
    have hm_eq : m = 85 + (m - 85) := by omega
    have h0 : 85 + (m - 85) = 0 := by
      have hprop := c5101_1 ⟨m - 85, by omega⟩
      rw [hm_eq] at h
      exact hprop h
    omega
  have hcrit := criterio_algebraico_universal_390 5101 h2ne
    (gp h17_5101 m).1 (gp h17_5101 m).2 4240 3425 hx2 hy2
  refine ⟨hnot, ?_, ?_, ?_⟩
  · intro hu
    exact hnot (hcrit.1.mpr (Or.inl hu))
  · intro hv
    exact hnot (hcrit.1.mpr (Or.inr hv))
  · intro hz2
    exact hnot (hcrit.2.mpr hz2)

/-- **Motor 4:** Testigos exactos en los extremos del bloque (`m = 85`, donde `D = 795, D' = 794`,
y `m = 169`, donde `D = 4110, D' = 3738`), junto con el testigo de necesidad en `m = 0` y `m = 425`
(donde `Z = (1, 0)` y `D + D' = 0` en `ZMod 5101`). -/
theorem testigos_frontera_y_necesidad_m0_390 :
    (gp h17_5101 85 = ((1712 : ZMod 5101), (476 : ZMod 5101)) ∧
     (1712 : ZMod 5101) * 3425 + 476 * 4240 = (795 : ZMod 5101) ∧
     -((1712 : ZMod 5101) * 3425) + 476 * 4240 = (794 : ZMod 5101)) ∧
    (gp h17_5101 169 = ((4340 : ZMod 5101), (2306 : ZMod 5101)) ∧
     (4340 : ZMod 5101) * 3425 + 2306 * 4240 = (4110 : ZMod 5101) ∧
     -((4340 : ZMod 5101) * 3425) + 2306 * 4240 = (3738 : ZMod 5101)) ∧
    (gp h17_5101 0 = ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     gp h17_5101 425 = ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     ((1 : ZMod 5101) * 3425 + 0 * 4240) + (-((1 : ZMod 5101) * 3425) + 0 * 4240) = 0) := by
  dsimp only [h17_5101, gp, gpBinAux, gm]
  decide

/-- **Teorema Maestro #390:** conjunción certificada de `c5101_1`, la geometría de orden `425`,
la exclusión estricta sobre todo `85 ≤ m ≤ 169` y el testigo de necesidad en `m = 0, 425`. -/
theorem teorema_390_maestro :
    (∀ r : Fin 85, check5101Prop (85 + r.val)) ∧
    (gp h17_5101 425 = ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     gp h17_5101 85 ≠ ((1 : ZMod 5101), (0 : ZMod 5101)) ∧
     gp h17_5101 25 ≠ ((1 : ZMod 5101), (0 : ZMod 5101))) ∧
    (∀ m : ℕ, 85 ≤ m → m ≤ 169 →
      (gp h17_5101 m).1 ≠ 0 ∧ (gp h17_5101 m).2 ≠ 0 ∧
      (gm (gp h17_5101 m) (gp h17_5101 m)).2 ≠ 0) := by
  refine ⟨c5101_1, geometria_norma_y_orden_425_h17_390.2.2.2.2.2, ?_⟩
  intro m hlo hhi
  have h := exclusion_estricta_bloque_85_169_390 m hlo hhi
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

#print axioms c5101_1
#print axioms geometria_norma_y_orden_425_h17_390
#print axioms criterio_algebraico_universal_390
#print axioms exclusion_estricta_bloque_85_169_390
#print axioms testigos_frontera_y_necesidad_m0_390
#print axioms teorema_390_maestro

end MILO.CierreAmpliado_4080_661.Bloque3
