module

public import OAI.NumberTheory.Langlands.TFun.TIso
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Transporting equations along a tensor functor

`Matches` is a square over the functor. Includes tactics-free API
for matching structural arrows, tensor products and sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D)
variable {X Y Z W : C} {X' Y' Z' W' : D}

/-- A commuting square over F. -/
def Matches (p : Mor (F X) X') (q : Mor (F Y) Y') (f : Mor X Y) (f' : Mor X' Y') : Prop :=
  F.map f ≫ₐ q = p ≫ₐ f'

def pairWire (p : Mor (F X) X') (q : Mor (F Y) Y') : Mor (F (X ⊗ₒ Y)) (X' ⊗ₒ Y') :=
  (F.mul ..).inv ≫ₐ p ⊗ₐ q

def bipWire (p : Mor (F X) X') (q : Mor (F Y) Y') : Mor (F (bip X Y)) (bip X' Y') :=
  (F.bipIso ..).hom ≫ₐ bip.map p q

def sumWire {ι : Type} [Finite ι] {X : ι → C} {X' : ι → D}
    (p : ∀ i, Mor (F (X i)) (X' i)) : Mor (F (bipro X)) (bipro X') :=
  (F.biproIso ..).hom ≫ₐ bipro.map p

namespace Matches

variable (p : Mor (F X) X') (q : Mor (F Y) Y') (r : Mor (F Z) Z')

theorem id : F.Matches p p (aid _) (aid _) := by simp [Matches]

theorem zero : F.Matches p q 0 0 := by simp [Matches]

theorem on_map (f : Mor X Y) : F.Matches (aid _) (aid _) f (F.map f) := by simp [Matches]

section
variable {F p q r} {s : Mor (F W) W'} {f : Mor X Y} {f' : Mor X' Y'}

theorem eq (h : F.Matches p q f f') : F.map f ≫ₐ q = p ≫ₐ f' := h

theorem seq {g : Mor Y Z} {g' : Mor Y' Z'} (h : F.Matches p q f f') (k : F.Matches q r g g') :
    F.Matches p r (f ≫ₐ g) (f' ≫ₐ g') := by
  rw [Matches, F.map_seq, Mor.seq_assoc, k.eq, raₐ% h.eq]

theorem add {g g'} (h : F.Matches p q f f') (k : F.Matches p q g g') :
    F.Matches p q (f + g) (f' + g') := by
  rw [Matches, F.map_add, Mor.add_seq, h.eq, k.eq, Mor.seq_add]

theorem sub {g g'} (h : F.Matches p q f f') (k : F.Matches p q g g') :
    F.Matches p q (f - g) (f' - g') := by
  rw [Matches, F.map_sub, Mor.sub_seq, h.eq, k.eq, Mor.seq_sub]

theorem inv {e : IsoA X Y} {e' : IsoA X' Y'} (h : F.Matches p q e.hom e'.hom) :
    F.Matches q p e.inv e'.inv := by
  rw [Matches]
  apply e'.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ← h.eq, ← Mor.seq_assoc, ← F.map_seq]
  simp

theorem tensor {g g'} (h : F.Matches p q f f') (k : F.Matches r s g g') :
    F.Matches (F.pairWire p r) (F.pairWire q s) (f ⊗ₐ g) (f' ⊗ₐ g') := by
  rw [Matches, pairWire]
  apply (F.mul ..).hom_isIso.cancel_left.mp
  rw [← raₐ% F.mul_nat]
  simp [pairWire, ← tMap_seq, h.eq, k.eq]

theorem wr (h : F.Matches p q f f') (r : Mor (F Z) Z') :
    F.Matches (F.pairWire p r) (F.pairWire q r) (f ▷ₐ _) (f' ▷ₐ _) :=
  h.tensor (id F r)

theorem wl (h : F.Matches p q f f') (r : Mor (F Z) Z') :
    F.Matches (F.pairWire r p) (F.pairWire r q) (_ ◁ₐ f) (_ ◁ₐ f') :=
  (id F r).tensor h

theorem unique (h : F.Matches p q f f') {g g'} (k : F.Matches p q g g')
    (u : p.IsIso) (e : f = g) : f' = g' :=
  u.cancel_left.mp (by rw [← h.eq, ← k.eq, e])

theorem iso (h : F.Matches p q f f') (u : p.IsIso) (v : q.IsIso) (i : f.IsIso) : f'.IsIso :=
  .of_seq_right (by rw [← h.eq]; exact (F.map_isIso i).seq v) u

end

theorem assoc :
    F.Matches (F.pairWire (F.pairWire p q) r) (F.pairWire p (F.pairWire q r))
      (tAssoc ..).hom (tAssoc ..).hom := by
  rw [Matches]
  apply (F.mul ..).hom_isIso.cancel_left.mp
  apply ((tRight _).map_isIso (F.mul ..).hom_isIso).cancel_left.mp
  change (F.mul ..).hom ▷ₐ _ ≫ₐ _ = (F.mul ..).hom ▷ₐ _ ≫ₐ _
  rw [raₐ% F.assoc]
  simp only [pairWire, Mor.seq_assoc, IsoA.hom_inv_seq]
  rw [← raₐ% tMap_seq, ← tMap_seq]
  simp only [IsoA.hom_inv_seq, Mor.aid_seq]
  exact (tAssoc_nat ..).symm

theorem braid : F.Matches (F.pairWire p q) (F.pairWire q p) (tBraid ..).hom (tBraid ..).hom := by
  rw [Matches]
  apply (F.mul ..).hom_isIso.cancel_left.mp
  rw [raₐ% F.braid]
  simp only [pairWire, Mor.seq_assoc, IsoA.hom_inv_seq, tBraid_nat]

theorem lunit : F.Matches (F.pairWire F.unit.inv p) p (tLUnit ..).hom (tLUnit ..).hom := by
  rw [Matches]
  apply (F.mul ..).hom_isIso.cancel_left.mp
  apply ((tRight _).map_isIso F.unit.hom_isIso).cancel_left.mp
  change F.unit.hom ▷ₐ _ ≫ₐ _ = F.unit.hom ▷ₐ _ ≫ₐ _
  rw [raₐ% F.lunit]
  simp only [pairWire, Mor.seq_assoc, IsoA.hom_inv_seq]
  rw [← raₐ% tMap_seq]
  simp only [IsoA.hom_inv, Mor.aid_seq, tLUnit_nat]

theorem runit : F.Matches (F.pairWire p F.unit.inv) p (tRUnit ..).hom (tRUnit ..).hom := by
  rw [Matches]
  apply (F.mul ..).hom_isIso.cancel_left.mp
  apply ((tLeft _).map_isIso F.unit.hom_isIso).cancel_left.mp
  change _ ◁ₐ F.unit.hom ≫ₐ _ = _ ◁ₐ F.unit.hom ≫ₐ _
  rw [raₐ% F.runit]
  simp only [pairWire, Mor.seq_assoc, IsoA.hom_inv_seq]
  rw [← raₐ% tMap_seq]
  simp only [IsoA.hom_inv, Mor.aid_seq, tRUnit_nat]

theorem fst : F.Matches (F.bipWire p q) p bip.fst bip.fst := by
  simp [Matches, bipWire]

theorem snd : F.Matches (F.bipWire p q) q bip.snd bip.snd := by
  simp [Matches, bipWire]

theorem inl : F.Matches p (F.bipWire p q) bip.inl bip.inl := by
  simp [Matches, bipWire]

theorem inr : F.Matches q (F.bipWire p q) bip.inr bip.inr := by
  simp [Matches, bipWire]

section
variable {F p q r}

theorem bip_in {f f'}
    (h : F.Matches p q (f ≫ₐ bip.fst) (f' ≫ₐ bip.fst))
    (k : F.Matches p r (f ≫ₐ bip.snd) (f' ≫ₐ bip.snd)) :
    F.Matches p (F.bipWire q r) f f' := by
  apply bip.ext_in <;> rw [Mor.seq_assoc, Mor.seq_assoc]
  · rw [← (fst F ..).eq, ← Mor.seq_assoc, ← F.map_seq, h.eq]
  · rw [← (snd F ..).eq, ← Mor.seq_assoc, ← F.map_seq, k.eq]

theorem bip_out {f f'}
    (h : F.Matches p r (bip.inl ≫ₐ f) (bip.inl ≫ₐ f'))
    (k : F.Matches q r (bip.inr ≫ₐ f) (bip.inr ≫ₐ f')) :
    F.Matches (F.bipWire p q) r f f' := by
  apply (F.bipIso ..).inv_isIso.cancel_left.mp
  apply bip.ext_out
  · simp only [bipWire]
    simpa [F.map_seq] using h.eq
  · simp only [bipWire]
    simpa [F.map_seq] using k.eq

theorem lift {f f' g g'} (h : F.Matches p q f f') (k : F.Matches p r g g') :
    F.Matches p (F.bipWire q r) (bip.lift f g) (bip.lift f' g') := by
  apply bip_in
  · simpa using h
  · simpa using k

theorem desc {f f' g g'} (h : F.Matches p r f f') (k : F.Matches q r g g') :
    F.Matches (F.bipWire p q) r (bip.desc f g) (bip.desc f' g') := by
  apply bip_out
  · simpa using h
  · simpa using k

end

variable {ι : Type} [Finite ι] {A : ι → C} {A' : ι → D}
variable (a : ∀ i, Mor (F (A i)) (A' i))

theorem incl (i : ι) : F.Matches (a i) (F.sumWire a) (bipro.incl _ i) (bipro.incl _ i) := by
  simp [Matches, sumWire]

theorem proj (i : ι) : F.Matches (F.sumWire a) (a i) (bipro.proj _ i) (bipro.proj _ i) := by
  simp [Matches, sumWire]

variable {F a p}

theorem sum_in {f f'}
    (h : ∀ i, F.Matches p (a i) (f ≫ₐ bipro.proj A i) (f' ≫ₐ bipro.proj A' i)) :
    F.Matches p (F.sumWire a) f f' := by
  apply bipro.ext_in
  intro i
  rw [Mor.seq_assoc, Mor.seq_assoc, ← (proj F ..).eq, ← Mor.seq_assoc,
      ← F.map_seq, (h i).eq]

theorem sum_out {f f'}
    (h : ∀ i, F.Matches (a i) p (bipro.incl A i ≫ₐ f) (bipro.incl A' i ≫ₐ f')) :
    F.Matches (F.sumWire a) p f f' := by
  apply (F.biproIso ..).inv_isIso.cancel_left.mp
  apply bipro.ext_out
  intro i
  simpa [sumWire, F.map_seq] using (h i).eq

theorem sumLift {f f'} (h : ∀ i, F.Matches p (a i) (f i) (f' i)) :
    F.Matches p (F.sumWire a) (bipro.lift f) (bipro.lift f') := by
  apply sum_in
  intro i
  simpa using h i

theorem sumDesc {f f'} (h : ∀ i, F.Matches (a i) p (f i) (f' i)) :
    F.Matches (F.sumWire a) p (bipro.desc f) (bipro.desc f') := by
  apply sum_out
  intro i
  simpa using h i

theorem sumMap {B : ι → C} {B' : ι → D} {b : ∀ i, Mor (F (B i)) (B' i)}
    {f f'} (h : ∀ i, F.Matches (a i) (b i) (f i) (f' i)) :
    F.Matches (F.sumWire a) (F.sumWire b) (bipro.map f) (bipro.map f') := by
  apply sum_in
  intro i
  rw [bipro.map_proj, bipro.map_proj]
  exact (proj F a i).seq (h i)

end Matches
end OAI.NumberTheory.Langlands.TFun

