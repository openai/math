module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Cx
public import OAI.NumberTheory.Transcendence.Deep.Tray.Cut
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex

/-!
# Filtered complex of a tray frame

* `Frame.fil`: filtration as subcomplexes.
* `Frame.gr`: associated graded, implemented as filtration after cutting
  off at the next filtration degree (so we have easy representatives).
* `Frame.Hom.FQ`: filtered quasi-isomorphism; two out of three,
  implication for associated graded and for cut quotients, converse
  for finite length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray.Frame

open Function

variable {A B T S : Frame} {L L' : ℕ∞} {i i' : ℕ} {n : ℤ}
variable {R : Type*} [Ring R]

/-- Filtration subcomplexes. -/
def fil (T : Frame) (i : ℕ) : T.cx.Subcomplex where
  obj n := ((T.F i).piece n).toAddSubgroup
  d_mem _ _ hx := (T.F i).d_mem hx

section
variable (T)

lemma mem_fil {x : T.cx.E n} : x ∈ T.fil i n ↔ (x : T) ∈ T.F i := Iff.rfl

lemma fil_zero : T.fil 0 = ⊤ := by
  ext n x; simp [mem_fil]

lemma fil_anti : Antitone T.fil := fun _ _ h _ _ hx => T.F_anti h hx


lemma stable_fil (i : ℕ) (f : R →+* T.constants) :
    letI := T.scalar f
    (T.fil i).Stable R := by
  let := T.scalar f
  exact ⟨fun r _ hx => (T.F i).smul_mem (f r : T.deg0) hx⟩

instance (i : ℕ) : (T.fil i).Stable T.constants :=
  T.stable_fil i (.id _)

lemma fil_ι_bijective (h : (i : ℤ) ≤ n) : Bijective ((T.fil i).ι.f n) :=
  ⟨(T.fil i).val_injective,
   fun x => ⟨(T.fil i).sub x (T.deg_F_of_le h x.property), rfl⟩⟩

lemma fil_zero_bijective (n) : Bijective ((T.fil 0).ι.f n) :=
  ⟨(T.fil 0).val_injective,
   fun x => ⟨(T.fil 0).sub x (by simp [mem_fil]), rfl⟩⟩

lemma fil_zero_qiso : (T.fil 0).ι.Qiso :=
  (T.fil 0).ι.qiso_of_bijective T.fil_zero_bijective

/-- Value of an element in the total ring. -/
def filVal : (T.fil i).cx.E n →+ T :=
  (T.incl n).comp (T.fil i).val

lemma filVal_injective : Injective (T.filVal (i := i) (n := n)) :=
  GA.Piece.val_injective.comp (T.fil i).val_injective

def filMk (x : T) (hd : x ∈ T.deg n) (hf : x ∈ T.F i) : (T.fil i).cx.E n :=
  (T.fil i).sub ⟨x, hd⟩ hf

@[simp] lemma filVal_filMk (x : T) (hd : x ∈ T.deg n) (hf : x ∈ T.F i) :
    T.filVal (T.filMk x hd hf) = x := rfl

@[simp] lemma filVal_sub (x : T.cx.E n) (hx : x ∈ T.fil i n) :
    T.filVal ((T.fil i).sub x hx) = x := rfl

variable (x : (T.fil i).cx.E n)

@[simp] lemma filVal_deg : T.filVal x ∈ T.deg n := ((T.fil i).val x).property

@[simp] lemma filVal_mem : T.filVal x ∈ T.F i := (T.fil i).val_mem x

lemma coe_fil_val : ((T.fil i).val x : T) = T.filVal x := rfl

@[simp] lemma filVal_d {j} (h : n + 1 = j) :
    T.filVal ((T.fil i).cx.d h x) = T.d (T.filVal x) := rfl

@[simp] lemma filVal_const_smul (r : T.constants) :
    T.filVal (r • x) = r • T.filVal x := rfl

lemma fil_cycle : (T.fil i).cx.Cycle x ↔ T.d (T.filVal x) = 0 :=
  ((T.fil i).cycle_iff x).trans (CDGA.cycle_iff _)

lemma fil_bdry : (T.fil i).cx.Bdry x ↔
    ∃ y ∈ T.deg (n - 1), y ∈ T.F i ∧ T.d y = T.filVal x := by
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨_, T.filVal_deg y, T.filVal_mem y, rfl⟩
  · rintro ⟨y, hd, hf, hy⟩; exact ⟨T.filMk y hd hf, T.filVal_injective hy⟩

end

lemma At.fil (ha : T.At L) (hi : L ≤ i) : T.fil i = ⊥ := by
  ext n x
  rw [mem_fil, ha i hi, CDGA.DGIdeal.mem_bot]
  exact GA.Piece.val_eq_zero

lemma At.fil_zero (ha : T.At L) (hi : L ≤ i) (n) :
    Subsingleton ((T.fil i).cx.E n) := by
  rw [Cx.Subcomplex.cx_zero_iff, ha.fil hi]; rfl

lemma At.cx_zero (ha : T.At L) (hi : L ≤ i) (hn : (i : ℤ) ≤ n) :
    Subsingleton (T.cx.E n) :=
  have := ha.fil_zero hi n
  (T.fil_ι_bijective hn).surjective.subsingleton

namespace Hom

lemma mapsTo_fil (φ : T.Hom S) (i : ℕ) :
    φ.cx.MapsTo (T.fil i) (S.fil i) :=
  fun _ _ hx => φ.map_F hx

/-- Restricted cochain map. -/
def fil (φ : T.Hom S) (i : ℕ) : (T.fil i).cx ⟶ₖ (S.fil i).cx :=
  φ.cx.restrict (φ.mapsTo_fil i)

section
variable (φ : T.Hom S)

lemma fil_def (i) : φ.fil i = φ.cx.restrict (φ.mapsTo_fil i) := rfl

lemma fil_ι (i) : (S.fil i).ι.comp (φ.fil i) = φ.cx.comp (T.fil i).ι := rfl

@[simp] lemma fil_val (x : (T.fil i).cx.E n) :
    (S.fil i).val ((φ.fil i).f n x) = φ.cx.f n ((T.fil i).val x) := rfl

@[simp] lemma filVal_fil (x : (T.fil i).cx.E n) :
    S.filVal ((φ.fil i).f n x) = φ.f (T.filVal x) := rfl

lemma fil_semilinear_const (i) : (φ.fil i).Semilinear φ.constants :=
  φ.semilinear_const.restrict _

end

@[simp] lemma id_fil (T : Frame) (i) : (id T).fil i = .id _ := rfl

@[simp] lemma comp_fil (ψ : S.Hom A) (φ : T.Hom S) (i) :
    (ψ.comp φ).fil i = (ψ.fil i).comp (φ.fil i) := rfl

lemma fil_bijective_high (ha : T.At L) (ka : S.At L) (φ : T.Hom S) (hi : L ≤ i) (n) :
    Bijective ((φ.fil i).f n) :=
  ⟨fun _ _ _ => (ha.fil_zero hi n).elim ..,
   fun _ => ⟨0, (ka.fil_zero hi n).elim ..⟩⟩

namespace IsCut
variable {φ : T.Hom S} (h : φ.IsCut L)
include h

lemma fil_surjective (i n) : Surjective ((φ.fil i).f n) := by
  intro y
  obtain ⟨x, hf, hd, e⟩ := h.lifts_F_deg (S.filVal_mem y) (S.filVal_deg y)
  exact ⟨T.filMk x hd hf, S.filVal_injective e⟩

omit h

lemma shortExact (h : φ.IsCut i) : Cx.ShortExact (T.fil i).ι φ.cx where
  inj _ := (T.fil i).val_injective
  surj := h.component_surjective
  exact _ x :=
    GA.Piece.val_eq_zero.symm.trans
      (h.eq_zero.trans ((mem_fil _).symm.trans ((T.fil i).mem_iff x)))

lemma fil_shortExact (h : φ.IsCut i') (le : i ≤ i') :
    Cx.ShortExact (Cx.Subcomplex.inclusion (T.fil_anti le)) (φ.fil i) where
  inj _ := Cx.Subcomplex.inclusion_injective _
  surj := h.fil_surjective i
  exact n x := by
    rw [← S.filVal_injective.eq_iff, map_zero, filVal_fil, h.eq_zero]
    exact ⟨fun hx => ⟨T.filMk _ (T.filVal_deg x) hx, rfl⟩,
      by rintro ⟨y, rfl⟩; exact T.filVal_mem y⟩

end IsCut

lemma IsoFrame.fil_bijective {φ : T.Hom S} (h : φ.IsoFrame) (i n) :
    Bijective ((φ.fil i).f n) :=
  ⟨fun _ _ e => T.filVal_injective (h.injective (congrArg S.filVal e)),
   (h.isCut T.at_top).fil_surjective i n⟩

end Hom

/-! ## Associated graded -/

/-- Associated graded as the same filtration subcomplex in a cut
(minimizes nested quotient types and transport of structure). -/
abbrev gr (T : Frame) (i : ℕ) : Cx :=
  ((T.cut i.succ).fil i).cx

/-- Projection. -/
abbrev toGr (T : Frame) (i : ℕ) : (T.fil i).cx ⟶ₖ T.gr i :=
  (T.toCut i.succ).fil i

lemma gr_shortExact (T : Frame) (i : ℕ) :
    Cx.ShortExact (Cx.Subcomplex.inclusion (T.fil_anti (Nat.le_succ i))) (T.toGr i) :=
  (T.toCut_isCut _).fil_shortExact (Nat.le_succ i)

lemma toGr_surjective (T : Frame) (i n) : Surjective ((T.toGr i).f n) :=
  (T.gr_shortExact i).surj n

namespace Hom

/-- Map on associated graded. -/
abbrev gr (φ : T.Hom S) (i : ℕ) : T.gr i ⟶ₖ S.gr i :=
  (φ.cutMap le_rfl).fil i

lemma id_gr (T : Frame) (i : ℕ) : (id T).gr i = .id _ := by
  unfold gr; rw [id_cutMap, id_fil]

lemma comp_gr (ψ : S.Hom A) (φ : T.Hom S) (i : ℕ) :
    (ψ.comp φ).gr i = (ψ.gr i).comp (φ.gr i) := by
  unfold gr; rw [comp_cutMap _ _ le_rfl le_rfl, comp_fil]

lemma gr_toGr (φ : T.Hom S) (i : ℕ) :
    (φ.gr i).comp (T.toGr i) = (S.toGr i).comp (φ.fil i) :=
  congrArg (fun f => fil f i) (cutMap_comp φ (le_refl (i.succ : ℕ∞)))

lemma IsCut.cutMap {φ : T.Hom S} (h : φ.IsCut L) {K}
    (le : L' ≤ K) (k : L' ≤ L) : (φ.cutMap le).IsCut L' :=
  (T.toCut_isCut K).of_comp (by rw [cutMap_comp]; exact (S.toCut_isCut L').comp h k)

lemma IsCut.cutMap_iso {φ : T.Hom S} (h : φ.IsCut L)
    (k : L' ≤ L) : (φ.cutMap (le_refl L')).IsoFrame :=
  (h.cutMap le_rfl k).isoFrame (T.cut_level _)

lemma IsCut.gr_bijective {φ : T.Hom S} (h : φ.IsCut L) (hi : (i : ℕ∞) < L) (n) :
    Bijective ((φ.gr i).f n) :=
  (h.cutMap_iso (by simpa using Order.succ_le_of_lt hi)).fil_bijective i n

/-! ## Filtered quasi-isomorphism -/

/-- Quasi-isomorphism on all filtration subcomplexes. Equivalent to
quasi-isomorphism on underlying complexes and on associated gradeds.
For frames of finite filtration length it suffices to test the latter. -/
def FQ (φ : T.Hom S) : Prop := ∀ i, (φ.fil i).Qiso

variable {φ : T.Hom S} {ψ : S.Hom A}

lemma FQ.comp (k : ψ.FQ) (h : φ.FQ) : (ψ.comp φ).FQ :=
  fun i => (k i).comp (h i)

lemma FQ.cancel_left (k : ψ.FQ) : (ψ.comp φ).FQ ↔ φ.FQ :=
  ⟨fun h i => (k i).cancel_left (h i), k.comp⟩

lemma FQ.cancel_right (h : φ.FQ) : (ψ.comp φ).FQ ↔ ψ.FQ :=
  ⟨fun k i => (h i).cancel_right (k i), fun k => k.comp h⟩

lemma IsoFrame.fq (h : φ.IsoFrame) : φ.FQ :=
  fun i => (φ.fil i).qiso_of_bijective (h.fil_bijective i)

lemma qiso_fil_zero : (φ.fil 0).Qiso ↔ φ.cx.Qiso :=
  ⟨fun k => T.fil_zero_qiso.cancel_right (S.fil_zero_qiso.comp k),
   fun k => S.fil_zero_qiso.cancel_left (k.comp T.fil_zero_qiso)⟩

lemma FQ.qiso (h : φ.FQ) : φ.cx.Qiso := qiso_fil_zero.mp (h 0)

lemma FQ.gr (h : φ.FQ) (i) : (φ.gr i).Qiso :=
  ((T.gr_shortExact i).maps (S.gr_shortExact i) (φ.fil _) (φ.fil _) (φ.gr _)
    rfl (φ.gr_toGr i).symm).right (h _) (h _)

lemma qiso_fil_succ (h : (φ.gr i).Qiso) :
    (φ.fil (i+1)).Qiso ↔ (φ.fil i).Qiso :=
  have m := (T.gr_shortExact i).maps (S.gr_shortExact i) (φ.fil _) (φ.fil _) (φ.gr _)
    rfl (φ.gr_toGr i).symm
  ⟨fun k => m.mid k h, fun k => m.left k h⟩

lemma fq_iff : φ.FQ ↔ φ.cx.Qiso ∧ ∀ i, (φ.gr i).Qiso := by
  refine ⟨fun h => ⟨h.qiso, h.gr⟩, fun h i => ?_⟩
  induction i with
  | zero => exact qiso_fil_zero.mpr h.1
  | succ i ih => exact (qiso_fil_succ (h.2 i)).mpr ih

lemma qiso_fil_high (ha : T.At L) (ka : S.At L) (φ : T.Hom S) (hi : L ≤ i) :
    (φ.fil i).Qiso :=
  (φ.fil i).qiso_of_bijective (fil_bijective_high ha ka φ hi)

lemma fq_of_gr {l : ℕ} (ha : T.At l) (ka : S.At l)
    (h : ∀ i < l, (φ.gr i).Qiso) : φ.FQ := by
  intro i
  rcases le_total l i with e | e
  · exact qiso_fil_high ha ka φ (by exact_mod_cast e)
  · induction e using Nat.decreasingInduction with
    | self => exact qiso_fil_high ha ka φ le_rfl
    | of_succ _ e ih => exact (qiso_fil_succ (h _ e)).mp ih

lemma FQ.of_cut_square {g : T.Hom A} {j : S.Hom B} {a : A.Hom B}
    (h : φ.FQ) (hg : g.IsCut L) (hj : j.IsCut L)
    (e : j.comp φ = a.comp g) : a.FQ := by
  induction L using ENat.recTopCoe with
  | top =>
    refine ((hg.isoFrame T.at_top).fq.cancel_right).mp ?_
    rw [← e]
    exact (hj.isoFrame S.at_top).fq.comp h
  | coe l =>
    intro i
    rcases le_total l i with hi | hi
    · exact qiso_fil_high hg.level hj.level a (by exact_mod_cast hi)
    · exact ((hg.fil_shortExact hi).maps (hj.fil_shortExact hi)
        (φ.fil l) (φ.fil i) (a.fil i) rfl
        (by rw [← comp_fil, ← comp_fil, e])).right (h l) (h i)

lemma FQ.cutMap (h : φ.FQ) (L : ℕ∞) : (φ.cutMap (le_refl L)).FQ :=
  h.of_cut_square (T.toCut_isCut L) (S.toCut_isCut L) (φ.cutMap_comp _).symm

lemma fq_of_cut (h : φ.cx.Qiso) (k : ∀ i : ℕ, (φ.cutMap (le_refl (i : ℕ∞))).cx.Qiso) : φ.FQ :=
  fun i => ((T.toCut_isCut i).shortExact.maps (S.toCut_isCut i).shortExact
    (φ.fil i) φ.cx (φ.cutMap (le_refl (i : ℕ∞))).cx rfl
    (congrArg (fun g => CDGA.Hom.cx (toCDGA g)) (φ.cutMap_comp (le_refl (i : ℕ∞))).symm)).left h (k i)

end Hom
end OAI.NumberTheory.Transcendence.Tray.Frame
