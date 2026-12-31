module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket.Subbranch
public import OAI.NumberTheory.Langlands.AG.Multi
public import OAI.NumberTheory.Langlands.AG.EO.Bind
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.EO.Temple
public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
public import OAI.NumberTheory.Langlands.AG.GD.GDAcyclic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Underlay
import OAI.NumberTheory.Langlands.AG.Focus
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.GD.NormalizeAction
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform
import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic
import OAI.NumberTheory.Langlands.AG.ColoringZariski
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic

/-! # Masking a palette by a smaller branch -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket
open AG Space _root_.CategoryTheory palette

namespace Subbranch

variable {k : Type} [Field k] {X Z : Space k} {G : GD X}
  {f : Z ⟶ X} {F : G.Action f} {S : Subbranch F}
  {w : Wrap f}

structure Mask (S : Subbranch F) (w : Wrap f) where
  u : palette f Unit ⟶ palette S.proj Unit
  equivariant : (action F Unit).Equivariant (action S.act Unit) G.refl u
  wrap : Wrap S.proj
  pb : IsPullback (𝟙 _) (S.mark w) wrap.mark u

lemma branch (S : Subbranch F) (h : Branch f) : Branch S.proj :=
  S.closed.branch.comp h

lemma exists_mask [WrapAPI k] (S : Subbranch F) (w : Wrap f) : Nonempty (Mask S w) := by
  obtain ⟨v⟩ := WrapAPI.wrap (S.branch w.classifier.branch)
  let s : GD.Action.Span S.act F G.refl :=
    ⟨_, _, _, _, _, S.equivariant, S.act.equivariant_id⟩
  have g : s.Valid := by
    refine ⟨S.closed, ?_⟩
    have : IsIso (s.rel ≫ pb.fst _ _) := inferInstanceAs (IsIso (𝟙 S.W))
    have : IsIso (pb.fst (S.i ≫ f) (𝟙 X)) := (pb.isPullback ..).isIso_fst_of_isIso
    have : IsIso s.rel :=
      IsIso.of_isIso_comp_right s.rel (pb.fst _ _)
    exact (OpenImm.of_isIso _).etale
  obtain ⟨u,h,p⟩ := s.exists_unit g v w
  exact ⟨⟨u,h.equivariant,v,p⟩⟩

namespace Mask

open Langlands

variable (m : S.Mask w)

lemma over_proj : m.u ≫ palette.proj S.proj Unit = palette.proj f Unit :=
  hom_ext fun _ => m.equivariant.over

lemma patch : ptMap m.u ⁻¹' cap S.proj Unit = S.patch w := by
  have he : Set.range (ptMap m.wrap.mark) = cap S.proj Unit := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact m.wrap.mem _
    · refine cap_subset fun A _ x z i h p => ?_
      rw [h.ext (m.wrap.picked z), ← ptMap_point]
      exact Set.mem_range_self _
  rw [← he]
  exact m.pb.flip.range_ptMap.symm

end Mask

lemma sub (S : Subbranch F) (w : Wrap f) : S.patch w ⊆ cap f Unit := by
  rintro _ ⟨x,rfl⟩
  rw [mark,ptMap_comp]
  exact w.mem _

end Subbranch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket

end

/-! # Focus on smaller support via palette projection -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket
open AG Space _root_.CategoryTheory palette

namespace Subbranch

variable {k : Type} [Field k] {X Z : Space k} {G : GD X}
  {f : Z ⟶ X} {F : G.Action f} {S : Subbranch F}
  {w : Wrap f}

variable [WrapAPI k]

lemma patch_support (S : Subbranch F) (w : Wrap f) :
    EO.Support (action F Unit).gd (S.patch w) := by
  obtain ⟨m⟩ := S.exists_mask w
  rw [← m.patch]
  exact ⟨(closed_cap m.wrap.classifier.branch _).preimage (continuous_ptMap _),
    (stable_cap _ _).preimage m.equivariant.map⟩

lemma color_support (w : Wrap f) :
    EO.Support (action F Unit).gd (cap f Unit) :=
  ⟨closed_cap w.classifier.branch _, stable_cap _ _⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k] [FlatBasic k]

lemma Mask.pull_focus (m : S.Mask w) (hf : BRep f)
    {x : Op S.proj} {y : EO (action S.act Unit).gd (cap _ _)}
    (hy : EO.op y = m.wrap.focus x) :
    EO.op (EO.pull m.equivariant.map m.patch y) = S.focus w x := by
  let sq := EO.change _ m.patch
  have p : IsPullback (𝟙 _) (S.embark w) m.wrap.embark
      (EO.change_map _ m.patch) :=
    .of_bot (by exact m.pb) ((cancel_mono (locus.incl _)).mp (by
      rw [Category.assoc,Category.assoc,sq.w]
      exact m.pb.w)) sq
  have c := Carries.of_closed (closed_cap m.wrap.classifier.branch Unit)
  have j : BProper m.wrap.embark :=
    .of_comp m.wrap.classifier.closedImm.bproper c.rep

  rw [EO.op_pull, hy, Wrap.focus_apply, Op.post_base _ j c.rep sq p _ m.pb,
    (x.pick_base_any _ (S.closed.bproper.rep.comp hf) m.wrap.classifier.diagonal
      m.pb (pb.isPullback ..) m.over_proj (pickGraph (S.comm w)) rfl rfl).2]
  rfl

lemma focus_image (hf : BRep f)
    {x : Op S.proj} {y : EO (action F Unit).gd (S.patch w)}
    (hy : EO.op y = S.focus w x) :
    EO.op (EO.enlarge (S.sub w) y) = w.focus (S.enlarge x) := by
  have c := Carries.of_closed (closed_cap w.classifier.branch Unit)
  have d := Carries.of_closed (S.patch_support w).closed
  have b : BProper w.embark := .of_comp w.classifier.closedImm.bproper c.rep
  have v : BProper (S.embark w) :=
    .of_comp (S.closed.bproper.comp w.classifier.closedImm.bproper) d.rep
  have r : BProper (locus.sub (S.sub w)) := .of_comp d.proper c.rep
  rw [EO.op_enlarge (S.patch_support w) (color_support w), hy,
      focus, Wrap.focus_apply, enlarge,
      Op.post_pick _ w.comm hf w.classifier.diagonal S.closed.bproper _ (S.comm w) rfl,
      Op.post_post _ S.closed.bproper b c.rep _ _ (by rfl)]
  exact Op.post_post _ v r c.rep _ _ _

end Subbranch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket

end

/-! # Calibration through an approximable frame -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k]
  {X Y Z W : Space k} {G : GD X} {H : GD Y} {L : GD W}
  {π : Z ⟶ X} {P : G.Action π}
  {a : Y ⟶ Z} {b : Y ⟶ W} {c : W ⟶ X}

lemma factor
    (u : GD.Map H P.gd a) (v : GD.Map H L b)
    (d : GD.Map L G c) (ef : a ≫ π = b ≫ c)
    (ea : u.arr ≫ P.map.arr = v.arr ≫ d.arr) :
    ∃ e : GD.Map H (P.pull d).gd (pb.lift _ _ ef),
      e.arr ≫ (P.equivariant_pull d).map.arr = u.arr ∧
      e.arr ≫ (P.pull d).map.arr = v.arr := by
  refine ⟨(P.pull d).liftMap v _ rfl ?_, ?_, rfl⟩
  · intro A t
    apply Subtype.ext
    refine Prod.ext ?_ (v.tgt t)
    change P.act (d.arr.app _) _ _ = _
    refine Eq.trans ?_ (u.tgt t)
    apply P.act_congr
    · exact congrArg (·.app t) ea.symm
    · exact (u.src t).symm
  · exact hom_ext fun _ t => Subtype.ext (Prod.ext (congrArg (·.app t) ea.symm) (u.src t).symm)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

structure Slate (H : GD Y) : Prop where
  smooth : SmoothAtlas p Y
  arrows : Charted H.arr
  floor : H.Floor

structure Framed (L : GD W) : Prop where
  obj : PerfectQP W
  arrows : PerfectQP L.arr
  approx : L.Approximable p

/-- Temple property over a support. -/
def TempleOn (v : GD.Map H L b) (t : Set Y.Pt) :=
  ((H.restrictMap (Y.red t).ι).trans v).Temple

lemma TempleOn.mono [GD.TempleAPI k] {v : GD.Map H L b} {s t} (h : TempleOn v t)
    (e : s ⊆ t) : TempleOn v s := by
  have m : Set.MapsTo (ptMap (𝟙 _)) s t := fun _ z => by simpa using e z
  let i := (Y.red t).lift (Y.red s).ι fun x => map_mem_red _ m x.property
  exact h.pre ((H.restrictMap (Y.red s).ι).lift i rfl)

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [EOCalibrationAPI k] [EOShellAPI k] [AmpleAPI]
  [ChargeAPI k] [WK.StackAPI k] [GD.ThinsAPI k] [GD.TempleAPI k]

lemma calibrates {s} (hc : IsClosed s) (hs : P.gd.Stable s) (hshell : IsShell P s)
    (hy : Slate p H) (hw : Framed p L)
    (u : GD.Map H P.gd a) (v : GD.Map H L b)
    (d : GD.Map L G c) (ef : a ≫ π = b ≫ c)
    (ea : u.arr ≫ P.map.arr = v.arr ≫ d.arr)
    (h : TempleOn v (ptMap a ⁻¹' s)) :
    EO.Calibrates u (s := s) rfl := by
  obtain ⟨e, e₁, e₂⟩ := factor u v d ef ea
  have w : ptMap (pb.lift _ _ ef) ⁻¹' (ptMap (pb.fst π c) ⁻¹' s) =
      ptMap a ⁻¹' s := by
    ext
    rw [Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
    rfl
  have thin := hy.floor.thins (hc.preimage (continuous_ptMap _)) (hs.preimage u)
  have r : EO.Calibrates e w := by
    refine EO.calibrates_of_temple p (hc.preimage (continuous_ptMap _)) (hshell.pull d)
      hw.obj hw.arrows hw.approx hy.smooth hy.arrows hy.floor.flat thin ?_
    have f : GD.Transform v (e.trans (P.pull d).map) := .ofEq rfl e₂.symm
    exact h.of_transform (f.pre _)
  exact (r.post (b := (P.equivariant_pull d).map) (e' := rfl) hc rfl).congr rfl e₁

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket

end

/-!
# Lifting an operation with subbranch support

The trick here is the masking map from full palette to subbranch
palette. On the latter palette we apply **full**-cap calibration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket
open AG Space _root_.CategoryTheory palette

namespace Subbranch

variable {k : Type} [Field k] {X Z : Space k} {G : GD X}
  {f : Z ⟶ X} {F : G.Action f} {S : Subbranch F}
  {w : Wrap f}

variable {Y W : Space k} {H : GD Y} {L : GD W}
  {a : Y ⟶ palette f Unit} {b : Y ⟶ W} {c : W ⟶ X}

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

def Reach (u : GD.Map H (action F Unit).gd a) :=
  Slate p H ∧
  ∃ W, ∃ L : GD W, Framed p L ∧
    ∃ b : Y ⟶ W, ∃ v : GD.Map H L b, ∃ c : W ⟶ X, ∃ d : GD.Map L G c,
      a ≫ palette.proj f Unit = b ≫ c ∧
      u.arr ≫ (action F Unit).map.arr = v.arr ≫ d.arr ∧
      TempleOn v (ptMap a ⁻¹' cap f Unit)

variable [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [EOCalibrationAPI k] [EOShellAPI k] [AmpleAPI]
  [ChargeAPI k] [WK.StackAPI k] [GD.ThinsAPI k] [GD.TempleAPI k]
  [WrapAPI k] {u : GD.Map H (action F Unit).gd a}

lemma Mask.calibration (m : S.Mask w) (h : Reach p u)
    {t} (e : ptMap (a ≫ m.u) ⁻¹' cap S.proj Unit = t) :
    EO.Calibrates (u.trans m.equivariant.map) e := by
  subst t
  obtain ⟨hy,W,L,hw,b,v,c,d,ef,ea,ht⟩ := h
  have r : (a ≫ m.u) ≫ palette.proj S.proj Unit = b ≫ c := by
    rw [Category.assoc, m.over_proj, ef]
  refine calibrates p (closed_cap m.wrap.classifier.branch _) (stable_cap _ _)
    (shell m.wrap.classifier.branch _ _) hy hw _ v d r ea (ht.mono ?_)
  intro x hx
  apply S.sub w
  rw [← m.patch,Set.mem_preimage, ← ptMap_comp]
  exact hx

variable [Orientation k] [BMLaws (Space k)] [CycleAPI k]
  [ChowModelAPI k] [FlatBasic k]

theorem realize (S : Subbranch F) (w : Wrap f)
    (hg : G.Acyclic) (hf : BRep f) (x : Op S.proj)
    (h : Reach p u) :
    ∃ y : EO (action F Unit).gd (S.patch w),
      EO.op y = S.focus w x ∧ ∃ z, EO.charge z = EO.pull u rfl y := by
  obtain ⟨m⟩ := S.exists_mask w
  have := hg.obj
  have := palette.zariski (WrapAPI.colorable m.wrap.classifier.branch) Unit
  obtain ⟨v,hv⟩ := ((hg.action (action S.act Unit)).bijective_op (stable_cap _ _)
    (closed_cap m.wrap.classifier.branch Unit)).2 (m.wrap.focus x)
  refine ⟨_, m.pull_focus hf hv, ?_⟩

  have e : ptMap (a ≫ m.u) ⁻¹' cap S.proj Unit = ptMap a ⁻¹' S.patch w := by
    rw [← m.patch]
    ext
    simp [ptMap_comp]
  obtain ⟨z,r⟩ := (m.calibration p h e).lift v
  exact ⟨z,r.trans (EO.pull_trans _ _ _ _ _ _)⟩

end Subbranch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket

end

/-! # Smaller-support insertion criterion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket.Subbranch
open AG Space _root_.CategoryTheory palette Mint

variable {k : Type} [Field k]
  (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  [ChowBM k] [Biv (Space k)] [ChowCharge k] [Orientation k]

def Inserts :=
  ∀ {X Z : Space k} {G : GD X} {f : Z ⟶ X} {F : G.Action f}
    {A : Type} [Preorder A]
    (T : Node.Tower k A) (a : A) (_ : G.Acyclic) (_ : BRep f)
    (S : Subbranch F) (w : Wrap f)
    (i : (T.obj a).space ⟶ palette f Unit)
    (u : GD.Map (T.obj a).gd (action F Unit).gd i)
    (e : ptMap i ⁻¹' cap f Unit = (T.obj a).cap)
    (_ : ∃ b, ∃ h : a ≤ b, Reach p ((T.step h).map.trans u))
    (x : Op S.proj),
  ∃ y : EO (action F Unit).gd (S.patch w),
    EO.op y = S.focus w x ∧
    ∃ z : EO (action F Unit).gd (cap f Unit),
      EO.op z = w.focus (S.enlarge x) ∧
      Underlay T a (EO.pull u e z) u y

theorem inserts
    [EOCalibrationAPI k] [EOShellAPI k] [AmpleAPI]
    [ChargeAPI k] [WK.StackAPI k] [GD.ThinsAPI k] [GD.TempleAPI k]
    [WrapAPI k] [BMLaws (Space k)] [CycleAPI k]
    [ChowModelAPI k] [FlatBasic k] :
    Inserts (k:=k) p := by
  rintro _ _ _ _ _ _ _ T a hg hf S w i u e ⟨b,h,r⟩ x
  obtain ⟨y,g,z,l⟩ := realize p S w hg hf x r
  have m := (Set.preimage_mono (S.sub w)).trans e.subset
  refine ⟨y, g, _, S.focus_image hf g, S.patch_support w,
    m, ?_, _,h,z,l⟩
  exact (EO.pull_enlarge (S.patch_support w) (color_support w) _ u rfl e m y).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Subpacket.Subbranch

end
