import Mathlib.Data.ZMod.Basic

/-!
# Teorema #390 de MILO (`c5101_1`)

Extracto autocontenido del Teorema #390 del Índice Maestro de MILO, correspondiente al
segundo bloque de 85 exponentes (`85 ≤ m ≤ 169`) del cierre auxiliar en `ZMod 5101` del
Código #3 (`FORMAL_N3/Codigo03_MILO4080_661_Bloque3_Constantes_Log661_CierreAux.lean`, línea 154).

- Autor: Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia).
- Verificación: Lean 4.36.0 + Mathlib (`0 sorry`, sin `native_decide`, axiomas estándar).
-/

namespace MILO.CierreAmpliado_4080_661.Bloque3

abbrev GZ (s : ℕ) := ZMod s × ZMod s

def gm {s : ℕ} (z w : GZ s) : GZ s :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

def gpBinAux {s : ℕ} : ℕ → GZ s → ℕ → GZ s → GZ s
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc
      else gpBinAux fuel (gm b b) (e / 2) (if e % 2 = 1 then gm acc b else acc)

def gp {s : ℕ} (z : GZ s) (e : ℕ) : GZ s :=
  gpBinAux 20 z e (1, 0)

def h17_5101 : GZ 5101 := (3160, 2735)
def h661_5101 : GZ 5101 := (681, 995)

abbrev check5101Prop (m : ℕ) : Prop :=
  let Z := gp h17_5101 m
  let D := Z.1 * (3425 : ZMod 5101) + Z.2 * (4240 : ZMod 5101)
  let Dp := -(Z.1 * (3425 : ZMod 5101)) + Z.2 * (4240 : ZMod 5101)
  (D = Dp ∨ D + Dp = 0) → m = 0

/-- **Teorema #390 del Índice Maestro de MILO (`c5101_1`, Código #3, Bloque 3):**
certifica en el núcleo de Lean 4 que los 85 exponentes `m = 85 + r` (`r ∈ Fin 85`, i.e.,
`85 ≤ m ≤ 169`) en `ZMod 5101` satisfacen `check5101Prop (85 + r.val)`. -/
theorem c5101_1 : ∀ r : Fin 85, check5101Prop (85 + r.val) := by decide

#print axioms c5101_1

end MILO.CierreAmpliado_4080_661.Bloque3
