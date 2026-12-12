module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CScaled
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelMark
public import OAI.NumberTheory.Transcendence.Modularity.EC.Hom


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Matrix

variable {R S : Type} [CommRing R] [CommRing S]

lemma Vec.reduce_mod {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (x : Col) :
    reduce h (Col.mod n x) = Col.mod m x :=
  funext (Col.cast_mod h x)

namespace Mark
variable {n m : ℕ} [NeZero n] [NeZero m] (α : Mark n R)

/-- Marked column. -/
def col : Col →+ α.E.Pt := α.mark.comp (Col.mod n)

lemma col_apply (x) : α.col x = α.mark (Col.mod n x) := rfl

lemma range_col : Set.range α.col = Set.range α.mark :=
  (Col.mod_surjective n).range_comp α.mark

@[simp] lemma post_col {F : EC S} (f : α.E.Pt →+ F.Pt) (x) :
    (α.post f).col x = f (α.col x) := rfl

@[simp] lemma map_col (f : R →+* S) (x) :
    (α.map f).col x = (α.col x).map f := rfl

lemma killed_col (x) : n • α.col x = 0 := α.killed _

@[simp] lemma col_level (x) : α.col (n • x) = 0 := by rw [map_nsmul, killed_col]

lemma restrict_col (h : m ∣ n) (x) :
    (α.restrict h).col x = α.col ((n / m) • x) := by
  rw [col_apply, ← Vec.reduce_mod h, restrict_mark_reduce, map_nsmul]
  rfl

lemma change_col (g : GL (Fin 2) (ZMod n)) (A : ColMat)
    (h : A.map (ZHat.mod n) = g.val) (x) :
    (α.change g).col x = α.col (A *ᵥ x) := by
  rw [col_apply, change_mark, col_apply, Col.mod_mulVec, h]

lemma equiv_col (β : Mark n S) (u : α.E.Pt → β.E.Pt) :
    (∀ x, u (α.col x) = β.col x) ↔ (∀ x, u (α.mark x) = β.mark x) :=
  ((Col.mod_surjective n).forall (p := fun x => u (α.mark x) = β.mark x)).symm

lemma ext_col {β : Mark n R} (h : α.E = β.E)
    (hcol : ∀ x, (α.col x).val = (β.col x).val) : α = β :=
  ext h ((Col.mod_surjective n).forall.mpr hcol)

lemma Full.col_eq_zero {α : Mark n R} [Nontrivial R] (h : α.Full) (x) :
    α.col x = 0 ↔ Col.mod n x = 0 := by
  rw [col_apply, ← map_zero α.mark, h.injective.eq_iff]

end Mark

variable {l m n : Lvl} {g h : GLAd}

/-- Column condition. -/
def ColLink (α : Mark n R) (β : Mark m R) (hg : Scaled m n g)
    (φ : α.E.Hom β.E) : Prop :=
  ∀ x : Col, φ.pt (α.col (hg.left *ᵥ x)) = β.col x

/-- Compatibility on marking columns and kernel.

Kernel here refers only to base-ring points (no geometric assertion).
This ensures clean composition and cancellation laws without flatness
or fullness conditions on marks. In applications over fields, there
will also be a degree condition.
-/
structure BasicLinks (α : Mark n R) (β : Mark m R) (hg : Scaled m n g)
    (φ : α.E.Hom β.E) : Prop where
  marking : ColLink α β hg φ
  ker (P) : φ.pt P = 0 ↔ ∃ x, α.col (hg.ker *ᵥ x) = P

variable {α : Mark n R} {β : Mark m R} {γ : Mark l R}
variable {φ : α.E.Hom β.E} {ψ : β.E.Hom γ.E} {hg : Scaled m n g} {hh : Scaled l m h}

namespace ColLink

lemma right (H : ColLink α β hg φ) (x) :
    φ.pt (α.col ((n.val / m.val) • x)) = β.col (hg.right *ᵥ x) := by
  rw [← hg.left_right_mulVec, H]

lemma mul (H : ColLink α β hg φ) (J : ColLink β γ hh ψ) :
    ColLink α γ (hg.mul hh) (ψ.comp φ) := by
  intro x
  rw [EC.Hom.comp_pt, Scaled.left_mul hg hh, ← mulVec_mulVec, H, J]

lemma of_mul_left (H : ColLink α β hg φ)
    (J : ColLink α γ (hg.mul hh) (ψ.comp φ)) :
    ColLink β γ hh ψ := by
  intro x
  rw [← H, ← EC.Hom.comp_pt, mulVec_mulVec, ← Scaled.left_mul hg hh, J]

lemma ker (H : ColLink α β hg φ) (x) :
    φ.pt (α.col (hg.ker *ᵥ x)) = 0 := by
  rw [hg.ker_mulVec,H,β.col_level]

lemma map (H : ColLink α β hg φ) (f : R →+* S) :
    ColLink (α.map f) (β.map f) hg (φ.map f) := by
  intro x; rw [Mark.map_col, Mark.map_col, ← EC.Hom.map_pt', H]

lemma of_map (f : R →+* S) (hf : Function.Injective f)
    (H : ColLink (α.map f) (β.map f) hg (φ.map f)) :
    ColLink α β hg φ := by
  intro x; exact EC.Pt.map_injective hf ((φ.map_pt' _ _).trans (H x))

lemma one (e : m ≤ n) :
    ColLink α β (Scaled.one e) φ ↔
      ∀ x, φ.pt ((α.restrict e).mark x) = β.mark x := by
  rw [← (α.restrict _).equiv_col]
  unfold ColLink
  rw [Scaled.left_one e, ← nsmul_one]
  simp only [smul_mulVec, one_mulVec, Mark.restrict_col]

lemma one_self {β : Mark n R} {φ : α.E.Hom β.E} :
    ColLink α β (Scaled.one (le_refl n)) φ ↔ ∀ x, φ.pt (α.mark x) = β.mark x := by
  rw [one le_rfl]; apply forall_congr'; intro x
  rw [Mark.restrict_mark, Vec.inc_refl]

end ColLink

namespace BasicLinks

lemma of_marking (M : ColLink α β hg φ)
    (K : ∀ P, φ.pt P = 0 → ∃ x, α.col (hg.ker *ᵥ x) = P) :
    BasicLinks α β hg φ :=
  ⟨M,fun P => ⟨K P,by rintro ⟨x,rfl⟩; exact M.ker x⟩⟩

lemma congr (H : BasicLinks α β hg φ) {hh : Scaled m n h} (e : g = h) :
    BasicLinks α β hh φ := by subst h; exact H

lemma mul (H : BasicLinks α β hg φ) (J : BasicLinks β γ hh ψ) :
    BasicLinks α γ (hg.mul hh) (ψ.comp φ) := by
  apply of_marking (H.marking.mul J.marking)
  intro P e
  rw [EC.Hom.comp_pt,J.ker] at e
  obtain ⟨x,hx⟩ := e
  have e : φ.pt (P - α.col ((hg.mul hh).ker *ᵥ x)) = 0 := by
    rw [map_sub, Scaled.ker_mul hg hh, ← mulVec_mulVec, H.marking, hx, sub_self]
  obtain ⟨y,hy⟩ := (H.ker _).mp e
  refine ⟨hh.right *ᵥ y + x,?_⟩
  rw [mulVec_add, mulVec_mulVec, Scaled.ker_mul_right hg hh,map_add,hy, sub_add_cancel]

lemma of_mul_left (H : BasicLinks α β hg φ) (hs : Function.Surjective φ.pt)
    (J : BasicLinks α γ (hg.mul hh) (ψ.comp φ)) :
    BasicLinks β γ hh ψ := by
  apply of_marking (H.marking.of_mul_left J.marking)
  intro P e
  obtain ⟨Q,rfl⟩ := hs P
  rw [← EC.Hom.comp_pt,J.ker] at e
  obtain ⟨x,rfl⟩ := e
  exact ⟨x,by rw [Scaled.ker_mul hg hh, ← mulVec_mulVec,H.marking]⟩

lemma of_injective (hi : Function.Injective φ.pt) (M : ColLink α β hg φ) :
    BasicLinks α β hg φ := by
  apply of_marking M
  intro P e
  exact ⟨0,hi (by simp [e])⟩

lemma restrict (α : Mark n R) (e : m ≤ n) :
    BasicLinks α (α.restrict e) (Scaled.one e) (1 : α.E.End) :=
  of_injective (fun x y h => by simpa using! h)
    ((ColLink.one e).mpr fun _ => EC.Hom.one_pt _)

lemma refl (α : Mark n R) :
    BasicLinks α α (Scaled.one le_rfl) 1 :=
  of_injective (fun x y h => by simpa using h)
    (ColLink.one_self.mpr fun _ => EC.Hom.one_pt _)

lemma restrict_target (H : BasicLinks α β hg φ) (e : l ≤ m) :
    BasicLinks α (β.restrict e) (hg.mono_left e) φ := by
  have h := H.mul (restrict β e)
  rw [EC.Hom.one_comp] at h
  exact h.congr (mul_one g)

lemma restrict_source (e : l ≤ n) (hh : Scaled m l g) :
    BasicLinks (α.restrict e) β hh φ ↔ BasicLinks α β (hh.mono_right e) φ := by
  have h := restrict α e
  constructor
  · intro H
    have J := h.mul H
    rw [EC.Hom.comp_one] at J
    exact J.congr (one_mul g)
  · intro H
    apply h.of_mul_left (fun x => ⟨_, EC.Hom.one_pt x⟩)
    rw [EC.Hom.comp_one]
    exact H.congr (one_mul g).symm

lemma cast (H : BasicLinks α β hg φ) {α' : Mark n R} {β' : Mark m R}
    (e : α = α') (f : β = β') :
    BasicLinks α' β' hg (φ.cast (congrArg _ e) (congrArg _ f)) := by
  subst α' β'; exact H

lemma of_map (f : R →+* S) (hf : Function.Injective f)
    (H : BasicLinks (α.map f) (β.map f) hg (φ.map f)) :
    BasicLinks α β hg φ := by
  apply of_marking (ColLink.of_map f hf H.marking)
  intro P e
  obtain ⟨x,hx⟩ := (H.ker (P.map f)).mp (by rw [← EC.Hom.map_pt',e,EC.Pt.map_zero])
  exact ⟨x, EC.Pt.map_injective hf hx⟩

lemma pt_surjective {E : EC R} (f : R →+* S) (hf : Function.Bijective f) :
    Function.Surjective (fun P : E.Pt => P.map f) := by
  intro P
  let i := RingEquiv.ofBijective f hf
  let u : S →+* R := i.symm
  have l : u.comp f = RingHom.id R := RingHom.ext i.left_inv
  have r : f.comp u = RingHom.id S := RingHom.ext i.right_inv
  refine ⟨P.mapTo u (by rw [EC.map_map,l];rfl), EC.Pt.ext ?_⟩
  simp [r]

lemma map_of_bijective (H : BasicLinks α β hg φ) (f : R →+* S) (hf : Function.Bijective f) :
    BasicLinks (α.map f) (β.map f) hg (φ.map f) := by
  apply of_marking (H.marking.map f)
  intro P e
  obtain ⟨P,rfl⟩ := pt_surjective (E := α.E) f hf P
  rw [← EC.Hom.map_pt', ← EC.Pt.map_zero f] at e
  obtain ⟨x,rfl⟩ := (H.ker P).mp (EC.Pt.map_injective hf.1 e)
  exact ⟨x,rfl⟩

end BasicLinks

/-! ### Number of prescribed kernel points -/

/-- Parametrization of the points prescribed to be in the kernel. -/
def kerPt (α : Mark n R) (hg : Scaled m n g) : Col →+ α.E.Pt :=
  α.col.comp hg.ker.mulVecLin.toAddMonoidHom

lemma kerPt_apply (α : Mark n R) (hg : Scaled m n g) (x) :
    kerPt α hg x = α.col (hg.ker *ᵥ x) := rfl

lemma kerPt_ker [Nontrivial R] (ha : α.Full) (hg : Scaled m n g) :
    (kerPt α hg).ker = colSpan hg.right := by
  ext x
  change α.col (hg.ker *ᵥ x) = 0 ↔ _
  rw [ha.col_eq_zero,hg.mod_ker_mulVec]

lemma kerPt_index [Nontrivial R] (ha : α.Full) (hg : Scaled m n g) :
    Nat.card (kerPt α hg).range = (colSpan hg.right).index := by
  rw [← kerPt_ker ha, AddSubgroup.index_ker]

lemma ColLink.kerPt_le (M : ColLink α β hg φ) :
    (kerPt α hg).range ≤ φ.pt.ker := by
  rintro _ ⟨x,rfl⟩; exact M.ker x

lemma BasicLinks.kerPt_eq (H : BasicLinks α β hg φ) :
    (kerPt α hg).range = φ.pt.ker := by
  ext x; exact (H.ker x).symm

lemma basicLinks_of_card [Nontrivial R] (ha : α.Full) (M : ColLink α β hg φ)
    (hc : Nat.card φ.pt.ker ≤ (colSpan hg.right).index) [Finite φ.pt.ker] :
    BasicLinks α β hg φ := by
  rw [← kerPt_index ha] at hc
  apply BasicLinks.of_marking M
  exact fun _ e => (AddSubgroup.eq_of_le_of_card_ge M.kerPt_le hc).ge e

lemma BasicLinks.card [Nontrivial R] (H : BasicLinks α β hg φ) (ha : α.Full) :
    Nat.card φ.pt.ker = (colSpan hg.right).index := by
  rw [← H.kerPt_eq,kerPt_index ha]

end OAI.NumberTheory.Transcendence.Modularity.LLC
