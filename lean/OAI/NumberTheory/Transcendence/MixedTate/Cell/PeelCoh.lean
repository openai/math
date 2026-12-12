module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps

/-!
# Cohomology of a cut

* `c.shortExact`: short exact sequence from a cut.
* `botRestr`: restriction of a cohomology class to any bottom vertex.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Cell
open Cx ZArrow

variable {C : Type*} [Category* C] {A B : Cell C} {n k : ℤ}

namespace Cut
variable (c : A.Cut) (P : Cᵒᵖ ⥤ Cx)

@[simp] lemma val_pull_incl (x : (A.coh P).E n) (i : c.Lo) (q) :
    ((pull P c.incl).f n x).val i q = x.val i.val q := by
  simp [(c.incl_spot i).toRow.val_pull]

lemma val_pull_proj_hi (x : (c.high.coh P).E n) (i : c.Hi) (q) :
    ((pull P c.proj).f n x).val i.val q = x.val i q := by
  simp [(c.proj_spot i).toRow.val_pull]

lemma val_pull_proj_lo (x : (c.high.coh P).E n) (i : c.Lo) (q) :
    ((pull P c.proj).f n x).val i.val q = 0 := by
  simp [val_pull, Lo.ne]

lemma shortExact : ShortExact (pull P c.proj) (pull P c.incl) where
  inj n _ _ h := by
    ext i q
    rw [← val_pull_proj_hi, ← val_pull_proj_hi, h]
  surj n x := by
    refine ⟨⟨fun i q ↦ if h : c.keep i then x.val ⟨i,h⟩ q else 0, ?_⟩, ?_⟩
    · intro i q h
      split
      · exact x.supp _ _ h
      · rfl
    · ext i q
      simp [i.prop]; rfl
  exact n x := by
    constructor
    · intro h
      refine ⟨⟨fun i ↦ x.val i.val, fun _ ↦ x.supp _⟩, ?_⟩
      ext i q
      obtain ⟨j | j,rfl⟩ := c.equiv.surjective i
      · rw [equiv_inl, val_pull_proj_hi]
      · rw [equiv_inr, val_pull_proj_lo, ← val_pull_incl, h]
        rfl
    · rintro ⟨y,rfl⟩
      rw [← AddMonoidHom.comp_apply, ← Cx.comp_f, ← pull_comp, incl_proj, pull_zero]
      rfl

lemma bijective_pull_incl
    (h : Subsingleton ((c.high.coh P).H n))
    (h' : Subsingleton ((c.high.coh P).H (n+1))) :
    Function.Bijective ((pull P c.incl).H n) :=
  ⟨inj_of_exact_zero ((c.shortExact P).exact_mid n) h,
    surj_of_exact_zero ((c.shortExact P).exact_right rfl) h'⟩

end Cut

variable (A) (P : Cᵒᵖ ⥤ Cx)

lemma HShift_cancel (h : n+1=k) (x : (A.coh P).H k) :
    A.HShift P (show -1 + k = n by omega) ((A.shift (-1)).HShift P (by omega)
      ((pull P A.shiftCancelIso.hom).H k x)) = x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hx, HShift_cl _ _ (hx.map _),
    HShift_cl _ _ ((eShift_cycle ..).mpr (hx.map _))]
  congr 1; ext; simp [val_pull]

namespace Cut
variable {A}

lemma shortExact_δ (c : A.Cut) (h : n+1=k) (x : (c.low.coh P).H n) :
    (c.shortExact P).δ h x =
      c.high.HShift P (by omega) ((pull P c.attach).H n x) := by
  have e := (c.shortExact P).naturality (coneShortExact P c.attach)
    (pull P c.high.shiftCancelIso.hom) (pull P c.iso.hom) (𝟙 (c.low.coh P))
    (by change pull P _ ≫ _ = pull P _ ≫ _; rw [← pull_comp, ← pull_comp, iso_proj])
    (by change pull P _ ≫ _ = pull P _ ≫ _; rw [Category.comp_id, ← pull_comp, inCone_iso])
    h x
  rw [id_H, AddMonoidHom.id_apply] at e
  rw [← coneShortExact_δ P _ h, e, HShift_cancel _ _ h]

end Cut

section vertex
variable (i : A.ι)

def atomHEquiv (h : A.deg i + k = n) :
    ((A.atom i).coh P).H n ≃+ (P.obj (op (A.X i))).H k :=
  ((single (A.X i)).HShift P h).trans (isoHEquiv (cohSingleIso P _) _)

lemma atom_cycle (h : A.deg i + k = n)
    {x : ((A.atom i).coh P).E n} (hx : ((A.atom i).coh P).Cycle x) :
    (P.obj (op (A.X i))).Cycle (x.val () k) :=
  ((eShift_cycle P h x).mpr hx).map (cohSingleIso P _).hom

lemma atomHEquiv_cl (h : A.deg i + k = n)
    {x : ((A.atom i).coh P).E n} (hx : ((A.atom i).coh P).Cycle x) :
    A.atomHEquiv P i h (((A.atom i).coh P).cl x) =
      (P.obj (op (A.X i))).cl (x.val () k) := by
  rw [atomHEquiv, AddEquiv.trans_apply, HShift_cl _ _ hx, isoHEquiv_apply,
    Cx.Hom.H_cl _ ((eShift_cycle P h x).mpr hx)]
  rfl

variable (hi : A.BotDegree i)

/-- Restriction of a class to a bottom vertex. -/
def botRestr (hi : A.BotDegree i) (h : A.deg i + k = n) :
    (A.coh P).H n →+ (P.obj (op (A.X i))).H k :=
  (A.atomHEquiv P i h).toAddMonoidHom.comp ((pull P (A.botIncl i hi)).H n)

lemma botRestr_apply (h : A.deg i + k = n) (x : (A.coh P).H n) :
    A.botRestr P i hi h x =
      A.atomHEquiv P i h ((pull P (A.botIncl i hi)).H n x) := rfl

@[simp] lemma val_pull_botIncl (x : (A.coh P).E n) (u : Unit) (q) :
    ((pull P (A.botIncl i hi)).f n x).val u q = x.val i q := by
  simp [(A.botIncl_spot i hi u).toRow.val_pull]

include hi in
lemma bot_cycle (h : A.deg i + k = n) {x : (A.coh P).E n} (hx : (A.coh P).Cycle x) :
    (P.obj (op (A.X i))).Cycle (x.val i k) := by
  simpa using A.atom_cycle P i h (hx.map (pull P (A.botIncl i hi)))

lemma botRestr_cl (h : A.deg i + k = n) {x : (A.coh P).E n} (hx : (A.coh P).Cycle x) :
    A.botRestr P i hi h ((A.coh P).cl x) =
      (P.obj (op (A.X i))).cl (x.val i k) := by
  rw [botRestr_apply, Cx.Hom.H_cl _ hx, atomHEquiv_cl _ _ _ _ (hx.map _), val_pull_botIncl]

end vertex

variable {A}

lemma Hom.Row.botRestr_pull {f : A ⟶ B} {i : A.ι} {j : B.ι} {a : A.X i ⟶ℤ B.X j}
    (row : f.Row i j a)
    (hi : A.BotDegree i) (hj : B.BotDegree j)
    (h : A.deg i + k = n) (h' : B.deg j + k = n) (y : (B.coh P).H n) :
    A.botRestr P i hi h ((pull P f).H n y) =
      (act P a).H k (B.botRestr P j hj h' y) := by
  obtain ⟨x,hx,rfl⟩ := cl_surj y
  rw [Cx.Hom.H_cl _ hx, botRestr_cl _ _ _ _ _ (hx.map _), row.val_pull,
    botRestr_cl _ _ _ _ _ hx, Cx.Hom.H_cl _ (B.bot_cycle P j hj h' hx)]

lemma botRestr_cohAlong
    {D : Type*} [Category* D] (F : C ⥤ D) {S : Dᵒᵖ ⥤ Cx} (α : NatX P (F.op ⋙ S))
    (i : A.ι) (hi : A.BotDegree i)
    (h : A.deg i + k = n) (x : (A.coh P).H n) :
    (A.map F).botRestr S i hi h ((A.cohAlong F α).H n x) =
      (α.app _).H k (A.botRestr P i hi h x) := by
  obtain ⟨y,hy,rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ hy, botRestr_cl _ _ _ _ _ (hy.map _),
    botRestr_cl _ _ _ _ _ hy, Cx.Hom.H_cl _ (A.bot_cycle P i hi h hy)]
  rfl

lemma pull_sum_H_apply {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (x : (B.coh P).H n) :
    (pull P (∑ i ∈ s, f i)).H n x =
      ∑ i ∈ s, (pull P (f i)).H n x := by
  let ev : (A ⟶ B) →+ (A.coh P).H n :=
    ⟨⟨fun f ↦ (pull P f).H n x, by simp⟩, fun _ _ ↦ by simp⟩
  exact map_sum ev f s

lemma zero_of_pull_botIncl (hd : ∀ i j, A.deg i ≤ A.deg j)
    (x : (A.coh P).H n)
    (h : ∀ i, (pull P (A.botIncl i (hd i))).H n x = 0) :
    x = 0 := by
  rw [← AddMonoidHom.id_apply _ x, ← id_H, ← pull_id, ← sum_topProj_botIncl A hd,
    pull_sum_H_apply]
  simp [h]

lemma Cut.exact_of_botRestr_zero
    (c : A.Cut) (hd : ∀ i : c.Lo, A.BotDegree i.val)
    (x : (A.coh P).H n)
    (h : ∀ i : c.Lo, ∃ (k : ℤ) (e : A.deg i.val + k = n),
      A.botRestr P i.val (hd i) e x = 0) :
    x ∈ Set.range ((pull P c.proj).H n) := by
  refine ((c.shortExact P).exact_mid n x).mp
    (zero_of_pull_botIncl (A := c.low) P (fun i j ↦ hd i j.val) _ ?_)
  intro i
  obtain ⟨k,e,w⟩ := h i
  rw [← AddMonoidHom.comp_apply, ← comp_H, ← pull_comp, botIncl_incl _ _ (hd i)]
  exact (A.atomHEquiv P i.val e).map_eq_zero_iff.mp w

end OAI.NumberTheory.Transcendence.Cell
