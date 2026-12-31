module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Four joins give associativity of weave multiplication. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial

open scoped Ac
set_option autoImplicit false

open Dust

variable {N : Ac.{0}} [Tensor N]

section
variable {A B C D E F A' B' C' D' E' F' : N}
    {a : Mor (A ⊗ₒ B) D} {b : Mor (D ⊗ₒ C) F} {c : Mor (B ⊗ₒ C) E} {d : Mor (A ⊗ₒ E) F}
    {a' : Mor (A' ⊗ₒ B') D'} {b' : Mor (D' ⊗ₒ C') F'}
    {c' : Mor (B' ⊗ₒ C') E'} {d' : Mor (A' ⊗ₒ E') F'}

private def tensorMul (a : Mor (A ⊗ₒ B) D) (a' : Mor (A' ⊗ₒ B') D') :=
  (tInterchange ..).hom ≫ₐ a ⊗ₐ a'

private theorem tensor_assoc
    (h : a ▷ₐ C ≫ₐ b = (tAssoc ..).hom ≫ₐ A ◁ₐ c ≫ₐ d)
    (h' : a' ▷ₐ C' ≫ₐ b' = (tAssoc ..).hom ≫ₐ A' ◁ₐ c' ≫ₐ d') :
    tensorMul a a' ▷ₐ (C ⊗ₒ C') ≫ₐ tensorMul b b' =
    (tAssoc ..).hom ≫ₐ (A ⊗ₒ A') ◁ₐ tensorMul c c' ≫ₐ tensorMul d d' := by
  calc
    _ = (tInterchange ..).hom ▷ₐ _ ≫ₐ (tInterchange ..).hom ≫ₐ
        (a ▷ₐ C ≫ₐ b) ⊗ₐ (a' ▷ₐ C' ≫ₐ b') := by
          unfold tensorMul tInterchange
          strings
    _ = _ := by
      rw [h, h']
      unfold tensorMul tInterchange
      strings

private theorem sub_assoc
    (h : a' ▷ₐ C' ≫ₐ b' = (tAssoc ..).hom ≫ₐ A' ◁ₐ c' ≫ₐ d')
    {u : Mor A A'} {v : Mor B B'} {w : Mor C C'}
    {x : Mor D D'} {y : Mor E E'} {z : Mor F F'}
    (ha : a ≫ₐ x = u ⊗ₐ v ≫ₐ a')
    (hb : b ≫ₐ z = x ⊗ₐ w ≫ₐ b')
    (hc : c ≫ₐ y = v ⊗ₐ w ≫ₐ c')
    (hd : d ≫ₐ z = u ⊗ₐ y ≫ₐ d') :
    (a ▷ₐ C ≫ₐ b) ≫ₐ z = ((tAssoc ..).hom ≫ₐ A ◁ₐ c ≫ₐ d) ≫ₐ z := by
  simp only [Mor.seq_assoc, hb, hd]
  rw [← Mor.seq_assoc, tMap_seq_tMap, ha]
  conv => rhs; arg 2; rw [← Mor.seq_assoc, tMap_seq_tMap, hc]
  calc
    _ = (u ⊗ₐ v) ⊗ₐ w ≫ₐ a' ▷ₐ C' ≫ₐ b' := by strings
    _ = _ := by rw [h]; strings

end

variable {α : Type} [DecidableEq α]

private theorem twice {A B C : Finset α} (h : A ⊆ B) (s : Bits C) :
    (s.res B).res A = s.res A := by
  apply Subtype.ext
  simp only [Bits.res, Finset.inter_assoc, Finset.inter_eq_right.mpr h]

variable {F : Finset α} {a b c d e g : Cell α} {w : Weave N α}

public theorem turn (j : Join a b d) : Join b a d :=
  ⟨j.base.symm, j.dust.symm⟩

private theorem left (j : Join a b d) (fit : d.Fits F) : a.Fits F :=
  ⟨j.base.left.trans fit.sub, j.dust.left.trans fit.grains,
    fun hk => (fit.apart (j.dust.left hk)).mono_left j.base.left⟩

private theorem ext (v : w.Valid F) (fit : g.Fits F) {X} (x y : Mor X (w.v g))
    (h : ∀ s, x ≫ₐ w.coord g s = y ≫ₐ w.coord g s) : x = y := by
  have : x ≫ₐ w.inc g = y ≫ₐ w.inc g :=
    bipro.ext_in fun s => by rw [Mor.seq_assoc, Mor.seq_assoc]; exact h s
  simpa only [Mor.seq_assoc, v.split fit, Mor.seq_aid] using Mor.postcomp this (w.retract g)

public theorem fusion (v : w.Valid F)
    (j : Join a b d) (k : Join d c g) (r : Join b c e) (s : Join a e g)
    (fit : g.Fits F) :
    w.mult a b d ▷ₐ w.v c ≫ₐ w.mult d c g =
      (tAssoc ..).hom ≫ₐ w.v a ◁ₐ w.mult b c e ≫ₐ w.mult a e g := by
  have assoc :
      w.mul a b d ▷ₐ w.term c.A c.G ≫ₐ w.mul d c g =
        (tAssoc ..).hom ≫ₐ w.term a.A a.G ◁ₐ w.mul b c e ≫ₐ w.mul a e g :=
    tensor_assoc (v.book.assoc j.base k.base r.base s.base fit.sub)
      (v.rotor.strong.assoc j.dust k.dust r.dust s.dust fit.grains)
  apply ext v fit
  intro l
  have i := v.compat j (left k fit) (l.res d.G)
  have u := v.compat r (left (turn s) fit) (l.res e.G)
  rw [twice j.dust.left, twice j.dust.right] at i
  rw [twice r.dust.left, twice r.dust.right] at u
  exact sub_assoc assoc i (v.compat k fit l) u (v.compat s fit l)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Vial
