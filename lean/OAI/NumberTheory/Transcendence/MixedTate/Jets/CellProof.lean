module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellCoordinates
public import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
public import OAI.NumberTheory.Transcendence.Groups.Group.Dimension

/-!
# Cell theory: conclusion

Restrict to the diagonal factor of the cell and quotient by the kernel of the
compact-dual action. Its rationality gives the remaining rationality step in
the field tower.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

attribute [local instance 100] LieRing.ofAssociativeRing
open Groups Exponential.Siegel Matrix Flags Set

variable {g : ℕ}

variable {H M : Subgroup (GLFlag g)} {F : GLFlag g} {τ : Mat g}

def ineffective (H M : Subgroup (GLFlag g)) : Subgroup (L M) where
  carrier := {x | ActsTrivially H x.val}
  one_mem' := fun _ _ => by simpa using Moves.one _
  mul_mem' hx hy _ ha := by simpa [mul_assoc] using (hx _ ha).mul (hy _ ha)
  inv_mem' hx _ ha := by simpa [mul_assoc] using (hx _ ha).inv

theorem normal_ineffective (hle : M ≤ H) : (ineffective H M).Normal where
  conj_mem x hx y a ha := by
    simpa [mul_assoc] using hx _ (H.mul_mem (H.inv_mem (hle (L_le _ y.prop))) ha)

theorem closed_ineffective (H M : Subgroup (GLFlag g)) :
    ZClosed (ineffective H M : Set (L M)) := by
  change ZClosed {x : L M | ∀ a ∈ H, _}
  simp only [Set.ofPred_forall]
  exact zClosed_iInter fun _ => zClosed_iInter fun _ =>
    zClosed_act ((regular_const.mul regular_subtype_val).mul regular_const)
      regular_const regular_const

def ineffectiveSet (H M : Subgroup (GLFlag g)) : Set (GLFlag g) :=
  kernel M H (0 : Mat g)

theorem Moves.fix_iff {R : Type} [CommRing R] [Algebra ℂ R] {x y : Flag g R}
    (h : Moves F x y) (a : GLFlag g) :
    Moves a x x ↔ Moves (F * a * F⁻¹) y y :=
  ⟨fun hx => (h.mul hx).mul h.inv, fun hy => by simpa [mul_assoc] using (h.inv.mul hy).mul h⟩

def dimEffective (H M : Subgroup (GLFlag g)) :=
  zdim (M : Set (GLFlag g)) - zdim (ineffectiveSet H M)

private theorem dim_conj {u v : Set (GLFlag g)} (F)
    (he : ∀ x, x ∈ u ↔ F * x * F⁻¹ ∈ v) : zdim u = zdim v :=
  le_antisymm
    ((zdim_mono (show u ⊆ (fun x => F⁻¹*x*F) '' v from fun x hx =>
        ⟨_, (he x).mp hx, by simp [mul_assoc]⟩)).trans
      ((regular_const.mul regular_id).mul regular_const).zdim_image_le)
    ((zdim_mono (show v ⊆ (fun x => F*x*F⁻¹) '' u from fun x hx =>
        ⟨F⁻¹*x*F, (he _).mpr (by simpa [mul_assoc]), by simp [mul_assoc]⟩)).trans
      ((regular_const.mul regular_id).mul regular_const).zdim_image_le)

theorem Frame.dimEffective_eq (h : Frame τ F) (H : Subgroup (GLFlag g)) :
    dimEffective (inFrame H F) (inFrame (symMT τ) F) = effective H τ := by
  unfold dimEffective effective
  refine congrArg₂ _ (dim_conj F fun _ => mem_inFrame) (dim_conj F fun x => ?_)
  change (_ ∧ ∀ b ∈ _, Moves _ (0 : Mat g) _) ↔ (_ ∧ ∀ b ∈ _, Moves _ τ _)
  refine and_congr mem_inFrame ⟨fun hx b hb => ?_, fun hx b hb => ?_⟩
  · simpa [mul_assoc] using (h.moves.fix_iff _).mp (hx _ (in_frame F hb))
  · rw [h.moves.fix_iff]
    simpa [mul_assoc] using hx _ (mem_inFrame.mp hb)

variable {ι : Type} [Fintype ι] {u : (ι → ℂ) → Mat g}

theorem effective_dim [TangentTheory] (h : StarGraded H) (m : StarGraded M) (hle : M ≤ H)
    (f : Parametrizes H u)
    {d} (q : L M →* GL (Fin d) ℂ) (hq : Regular q) (he : q.ker = ineffective H M) :
    dimEffective H M = 2 * dimAll (P M) + dimAll q.range := by
  have hk : (q.ker.map (L M).subtype : Set (GLFlag g)) = ineffectiveSet H M := by
    rw [he]
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L_le _ x.prop, hx⟩
    · rintro ⟨ha, ht⟩
      exact ⟨⟨_, f.lineal h m.toGraded hle ha ht⟩, ht, rfl⟩
  have := m.closed_L.affine_subgroup
  have hd : dimAll q.range + zdim (ineffectiveSet H M) = dimAll (L M) := by
    rw [← hk, zdim_map_subtype, dimAll, zdim_univ_subgroup]
    exact hq.zdim_range_add_ker
  rw [dimEffective, m.dim, dim_param m.toGraded, m.same]
  omega

def bigBack (F : GLFlag g) (p : Param M) : GLFlag g := F * bigCell p * F⁻¹

theorem cell_back [TangentTheory] (m : Graded (inFrame M F))
    (hc : ZClosed (M : Set (GLFlag g))) :
    CellMap M (bigBack (M := inFrame M F) F) := by
  refine ⟨irr_param _, hc, (regular_const.mul regular_bigCell).mul regular_const,
    fun _ => mem_inFrame.mp (m.mem _), fun x hx => ?_⟩
  have hg := ((regular_const.mul regular_id).mul regular_const).mapsTo_zClosure
    (f := fun y => F * y * F⁻¹) (u := range (bigBack (M := inFrame M F) F))
    (by rintro _ ⟨p, rfl⟩; exact ⟨p, rfl⟩) (m.cell.dense (in_frame F hx))
  simpa [mul_assoc] using hg

variable [Chevalley] [TorusTheory]

theorem from_cell {N : Subgroup (GLFlag g)} (h : StarGraded H) (m : StarGraded M)
    (hle : M ≤ H) (f : Parametrizes H u)
    (hb : CellMap N (bigBack (M := M) F))
    {E : IntermediateField qbar ℂ} {j : ∀ r, FlagJet g ι r}
    (jet : JetData E N j)
    (hm : ∀ r, Moves F⁻¹ (j r) (jetMatrix r u)) :
    Tower E (dimAll (P M)) (dimEffective H M) (fun r => jetField (j r)) := by
  have := normal_ineffective hle
  obtain ⟨d, q, hq, he⟩ := (closed_ineffective H M).exists_quotient
  have := affine_module (P M)
  have := affine_module (Q M)
  have := m.closed_L.affine_subgroup
  have hc := hq.zClosed_monoidHom_range
  have hg : ZConnected (q.range : Set (GL (Fin d) ℂ)) := by
    simpa using (connected_L M).univ_subgroup.image hq
  have := hc.affine_subgroup
  have hr : Regular q.rangeRestrict := hq.subtype_mk _
  refine tower jet hb (x := Prod.fst) (q := fun a => q.rangeRestrict a.2.1)
    (y := fun a => a.2.2)
    ((regular_fst.prodMk (hr.comp' regular_snd.fst)).prodMk regular_snd.snd)
    ?_ (rat_module _) (rat_group hc hg) (rat_module _) rfl m.same
    (effective_dim h m hle f q hq he) ?_
  · rintro ⟨⟨x,l⟩,y⟩
    obtain ⟨a, rfl⟩ := q.rangeRestrict_surjective l
    exact ⟨(x,a,y), rfl⟩
  · intro r a b
    rw [(hm r).fix_iff, show F⁻¹ * ((bigBack F a)⁻¹ * bigBack F b) * F⁻¹⁻¹ =
      (bigCell a)⁻¹ * bigCell b by simp [bigBack, mul_assoc], f.collision h m.toGraded hle]
    refine and_congr_right (fun _ => and_congr_left fun _ => imp_congr_right fun _ => ?_)
    change a.2.1⁻¹ * b.2.1 ∈ ineffective H M ↔ _
    rw [← he, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, ← Subtype.val_inj]
    rfl

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Cell Groups Exponential.Siegel Analytic
open scoped Matrix.Norms.Elementwise

theorem CellTheory.assemblyStep [Chevalley] [TorusTheory] [Domains] : CellTheory where
  tower {g} {H} {τ} s {_} _ f hf hf0 E horb := by
    obtain ⟨F, h⟩ := frame s.siegel
    have t := Domains.sym_mt s.siegel
    have m := h.star_graded t
    obtain ⟨u, hu, hm⟩ := h.jet_param s f hf hf0
    have jet : JetData E (symMT τ) (invJet f) :=
      ⟨horb, fun hr => trunc_jetMatrix hr (regAt_subtype_val.comp hf.holAt).analyticAt⟩
    rw [← h.dimEffective_eq, mtDim, dite_eq_left (Domains.sym_loc t), ← h.dimension t _ rfl]
    exact from_cell (h.star_graded s) m
      (fun _ hx => mem_inFrame.mpr (s.mt_le (mem_inFrame.mp hx)))
      hu (cell_back m.toGraded t.qred.closed) jet hm

end OAI.NumberTheory.Transcendence.MixedTate.Jets
