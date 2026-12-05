module

public import Mathlib.GroupTheory.PresentedGroup

namespace OAI

@[expose] public section

/-!
# Group presentation of the two-torus filling

This is the companion paper’s group presentation, with
the arc and corner relations for (p,s,t,u) = (3,4,0,0). Capital letters
in relator names denote inverses. No identification of any manifold’s
fundamental group is made here.
-/

namespace Yamabe.FillingGroup

inductive Generator
  | a | b | c | d | e | f | g | h | i | j | k | l | x | y | w | z | v
  deriving DecidableEq

/-- Excludes the four crossings outside the subgroup in the four-cosets lemma. -/
def short : Generator → Bool
  | .x | .w | .z | .v => false
  | _ => true

inductive Relator
  | abc | adAD | aeAE | afAF | bdBD | beBE | bfBF | cdCD | ceCE | cfCF | pantsDEF
  | ghi | gjGJ | glGL | gkGK | hjHJ | hlHL | hkHK | ijIJ | ilIL | ikIK | jlk
  | axDX | bg | cyhY | ewjW | fzKZ | ivLV
  | dJ | exaX | dyJY | eblKL | gkZaz | fBL | gLVkv
  | iKZbz | eyLY | hlVlv | iVjv | iJWCw | fyKY | hZcz
  | xWx | xyWlZ | VZ | yVVW
  | arc | corner

variable {G : Type*} [Group G]

/-- Evaluation of a relator in an arbitrary group. -/
def word (φ : Generator → G) (r : Relator) : G :=
  let a := φ .a
  let b := φ .b
  let c := φ .c
  let d := φ .d
  let e := φ .e
  let f := φ .f
  let g := φ .g
  let h := φ .h
  let i := φ .i
  let j := φ .j
  let k := φ .k
  let l := φ .l
  let x := φ .x
  let y := φ .y
  let w := φ .w
  let z := φ .z
  let v := φ .v
  match r with
  | .abc => a * b * c
  | .adAD => a * d * a⁻¹ * d⁻¹
  | .aeAE => a * e * a⁻¹ * e⁻¹
  | .afAF => a * f * a⁻¹ * f⁻¹
  | .bdBD => b * d * b⁻¹ * d⁻¹
  | .beBE => b * e * b⁻¹ * e⁻¹
  | .bfBF => b * f * b⁻¹ * f⁻¹
  | .cdCD => c * d * c⁻¹ * d⁻¹
  | .ceCE => c * e * c⁻¹ * e⁻¹
  | .cfCF => c * f * c⁻¹ * f⁻¹
  | .pantsDEF => d * e * f
  | .ghi => g * h * i
  | .gjGJ => g * j * g⁻¹ * j⁻¹
  | .glGL => g * l * g⁻¹ * l⁻¹
  | .gkGK => g * k * g⁻¹ * k⁻¹
  | .hjHJ => h * j * h⁻¹ * j⁻¹
  | .hlHL => h * l * h⁻¹ * l⁻¹
  | .hkHK => h * k * h⁻¹ * k⁻¹
  | .ijIJ => i * j * i⁻¹ * j⁻¹
  | .ilIL => i * l * i⁻¹ * l⁻¹
  | .ikIK => i * k * i⁻¹ * k⁻¹
  | .jlk => j * l * k
  | .axDX => a * x * d⁻¹ * x⁻¹
  | .bg => b * g
  | .cyhY => c * y * h * y⁻¹
  | .ewjW => e * w * j * w⁻¹
  | .fzKZ => f * z * k⁻¹ * z⁻¹
  | .ivLV => i * v * l⁻¹ * v⁻¹
  | .dJ => d * j⁻¹
  | .exaX => e * x * a * x⁻¹
  | .dyJY => d * y * j⁻¹ * y⁻¹
  | .eblKL => e * b * l * k⁻¹ * l⁻¹
  | .gkZaz => g * k * z⁻¹ * a * z
  | .fBL => f * b⁻¹ * l⁻¹
  | .gLVkv => g * l⁻¹ * v⁻¹ * k * v
  | .iKZbz => i * k⁻¹ * z⁻¹ * b * z
  | .eyLY => e * y * l⁻¹ * y⁻¹
  | .hlVlv => h * l * v⁻¹ * l * v
  | .iVjv => i * v⁻¹ * j * v
  | .iJWCw => i * j⁻¹ * w⁻¹ * c⁻¹ * w
  | .fyKY => f * y * k⁻¹ * y⁻¹
  | .hZcz => h * z⁻¹ * c * z
  | .xWx => x * w⁻¹ * x
  | .xyWlZ => x * y * w⁻¹ * l * z⁻¹
  | .VZ => v⁻¹ * z⁻¹
  | .yVVW => y * v⁻¹ * v⁻¹ * w⁻¹
  | .arc => c * x⁻¹ * f * x * y * i
  | .corner => (y * z⁻¹) ^ 3 * c ^ 4

/-- Allows additional relations, as needed when the group maps onto a fundamental group. -/
structure Presentation (G : Type*) [Group G] where
  gen : Generator → G
  kills : ∀ r, word gen r = 1
  generates : Subgroup.closure (Set.range gen) = ⊤

def relators : Set (FreeGroup Generator) := Set.range (word FreeGroup.of)

abbrev Presented := PresentedGroup relators

theorem map_word {K : Type*} [Group K] (ψ : G →* K) (φ : Generator → G) (r : Relator) :
    ψ (word φ r) = word (ψ ∘ φ) r := by
  cases r <;> simp only [word, map_mul, map_inv, map_pow, Function.comp_apply]

def canonical : Presentation Presented where
  gen := PresentedGroup.of
  kills r := by
    change word (PresentedGroup.mk relators ∘ FreeGroup.of) r = 1
    rw [← map_word]
    exact PresentedGroup.one_of_mem ⟨r, rfl⟩
  generates := PresentedGroup.closure_range_of relators

end Yamabe.FillingGroup

end

end OAI
