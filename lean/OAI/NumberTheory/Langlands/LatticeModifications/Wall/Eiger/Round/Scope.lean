module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerDial

/-!
# The radial-probes kit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open Space Crewed Filter

namespace Eiger.Round

abbrev Key (S : Shape R) := Σ j : S.Panel, S.Seat j
abbrev Slice (S : Shape R) := R.meadow (Key S)

variable {A B : R.Alg} (i : Key S)

open Classical in
/-- Slice coordinates: the pivot entry stores U; in V it represents 1. -/
def pack (a : Key S → A) : S.LandVec A :=
  landVec (a i) fun j k => if (⟨j, k⟩:Key S) = i then 1 else a ⟨j, k⟩

def vec (v : Slice S A) := pack i (fun n => core.proj _ _ (v n))

open Classical in
def shift (v : Slice S A) (s : R.Coord A) : Slice S A :=
  (fun n => if n = i then v i + s else v n)

lemma shift_zero (v : Slice S A) : shift i v 0 = v := by
  unfold shift
  funext n
  split
  · subst n; exact add_zero _
  · rfl

lemma shift_map (φ : A ⟶ B) (v : Slice S A) (s : R.Coord A) :
    (Slice S).map φ (shift i v s) =
      shift i ((Slice S).map φ v) (R.line.map φ s) := by
  unfold shift
  funext n
  change (core.map _ φ).hom (if _ then _ else _) = _
  split
  · exact map_add ..
  · rfl

variable {f : Fan S} {O O' : Layer S}
    {Y : (f.baseJob O).Lift} {Y' : (f.baseJob O').Lift}

abbrev dir (Y : (f.baseJob O).Lift) : Y.space ⟶ f.land := Y.map ≫ prod.snd
abbrev base (Y : (f.baseJob O).Lift) : Y.space ⟶ O.space := Y.map ≫ prod.fst

structure Scope (Y : (f.baseJob O).Lift) (v : Slice S ⟶ f.land) where
  space : Space R.k
  project : space ⟶ Y.space
  coord : space ⟶ Slice S
  over : project ≫ dir Y = coord ≫ v

namespace Scope

variable {v : Slice S ⟶ f.land} (s : Scope Y v)

abbrev job : Job R.toGround := ⟨s.space, s.project ≫ Y.job.t⟩

structure Clear : Prop where
  clean : s.job.Clean
  roots : ∀ ⦃x⦄, s.job.param.RootPoint x → Y.job.param.RootPoint (ptMap s.project x)
  universal {W : Job R.toGround} (hw : W.Clean)
    (a : W.space ⟶ Y.space) (b : W.space ⟶ Slice S)
    (e : a ≫ Y.job.t = W.t) (h : a ≫ dir Y = b ≫ v) :
    ∃ c, c ≫ s.project = a ∧ c ≫ s.coord = b
  values (V : ValEnv R.k) (y : Y.space V.R) (b : Slice S V.R) :
    Y.job.param.val y ≠ 0 → (dir Y).app y = v.app b →
    ∃ x, s.project.app x = y ∧ s.coord.app x = b

instance : Nonempty (Scope Y v) :=
  ⟨⟨pb (dir Y) v, pb.fst .., pb.snd .., (pb.isPullback ..).w⟩⟩

end Scope

structure Telescope (f : Fan S) where
  lens : Key S → (Slice S ⟶ f.land)
  sees (i : Key S) {A : R.Alg} (b : Slice S A) :
    f.Represents (vec i b) ((lens i).app b)
  scope {O : Layer S} (Y : (f.baseJob O).Lift) (i : Key S) : Scope Y (lens i)
  clear {O : Layer S} {Y : (f.baseJob O).Lift} (i : Key S) :
    O.Valid → Y.Noble → (scope Y i).Clear

class ScopeAPI (S : Shape R) : Prop where
  exists_tele (f : Fan S) : Nonempty (Telescope f)

namespace Scope

variable {v : Slice S ⟶ f.land} (s : Scope Y v) (D : Dial S)

abbrev coef (t : R.line A) : R.Coord A := t

def tweak : s.space ×ₛ R.line ⟶ Slice S where
  app x := shift i (s.coord.app x.1) (D.mist (s.job.t.app x.1) * coef x.2)
  naturality φ x := by
    change shift i (s.coord.app (s.space.map φ x.1))
      (D.mist (s.job.t.app (s.space.map φ x.1)) * (_:R.Coord _)) = _
    erw [s.coord.naturality, s.job.t.naturality, ← D.mist_map, shift_map]
    exact congrArg _ (map_mul (core.map _ φ).hom _ _).symm

def probe : Probe Y where
  space := s.space ×ₛ R.line
  src := prod.fst ≫ s.project
  dst := prod.lift (prod.fst ≫ s.project ≫ base Y) (s.tweak i D ≫ v)

section
variable [ChartedAPI R.k] [FloatAPI R.toGround]

lemma floats (h : s.Clear) : Floats (prod.fst (X := s.space) (Y := R.line)) :=
  (R.line_buoyant.prod_fst _).floats h.clean.charted

lemma fine (h : s.Clear) : (s.probe i D).Fine := by
  have f := s.floats h
  refine ⟨⟨f.charted, f.normal h.clean.normal, ?_⟩, rfl⟩
  rw [← Job.preimage_nz (X':=s.job) (f := prod.fst) rfl]
  exact h.clean.dense.preimage f.isOpenMap

lemma tended [DeltaAPI R.toGround] (h : s.Clear)
    (a : (s.probe i D).space ⟶ Y.space) :
    ((s.probe i D).link a).Tended := by
  intro x hx
  change Y.job.param.RootPoint (ptMap (prod.fst ≫ s.project) x)
  erw [ptMap_comp]
  apply h.roots
  exact (s.fine i D h).toClean.rooted h.clean (s.floats h).isOpenMap
    (Job.preimage_nz rfl).symm hx
end

variable {D} {D' : Dial S} (m : D.Closer D')

def narrow : s.space ×ₛ R.line ⟶ s.space ×ₛ R.line where
  app x := (x.1, m.r (s.job.t.app x.1) * coef x.2)
  naturality φ x := by
    refine Prod.ext rfl ?_
    change m.r (s.job.t.app (s.space.map φ x.1)) * coef _ = _
    erw [s.job.t.naturality, ← m.r_map]
    exact (map_mul (core.map _ φ).hom _ _).symm

lemma narrow_tweak :
    s.narrow m ≫ s.tweak i D' = s.tweak i D := by
  ext A x : 1
  change shift i _ (_ * (_ * _)) = shift i _ _
  erw [← mul_assoc, m.mist_eq]
  rfl

lemma narrow_dst :
    s.narrow m ≫ (s.probe i D').dst = (s.probe i D).dst :=
  prod.hom_ext rfl (show s.narrow m ≫ s.tweak i D' ≫ v = s.tweak i D ≫ v by
    rw [← Category.assoc, narrow_tweak])

lemma sim (s' : Scope Y' v) (h : s.Clear) (h' : s'.Clear)
    (a : O.Map O') (ha : a.e = 1)
    (g : Y.space ⟶ Y'.space) (e : g ≫ Y'.map = Y.map ≫ f.changeLayer a)
    (m : D.Closer D') :
    (s.probe i D).To (s'.probe i D') (f.changeLayer a) g := by
  have e₁ : g ≫ base Y' = base Y ≫ a.map := congrArg (· ≫ prod.fst) e
  have e₂ : g ≫ dir Y' = dir Y := congrArg (· ≫ prod.snd) e
  have et : (s.project ≫ g) ≫ Y'.job.t = s.job.t := by
    change _ ≫ Y'.map ≫ _ = _
    rw [Category.assoc, ← Category.assoc g, e, Category.assoc,
      f.change_t _ ha]
  obtain ⟨c, pc, qc⟩ := h'.universal h.clean (s.project ≫ g) s.coord et
    (by rw [Category.assoc, e₂, s.over])
  have t : c ≫ s'.job.t = s.job.t := by
    change c ≫ s'.project ≫ _ = _
    rw [← Category.assoc, pc]; exact et
  let r := prod.map c (𝟙 R.line)
  have rt : r ≫ s'.tweak i D = s.tweak i D := by
    ext A x : 1
    change shift i ((c ≫ s'.coord).app x.1)
      (D.mist ((c ≫ s'.job.t).app x.1) * _) = _
    rw [qc, t]
    rfl
  refine ⟨r ≫ s'.narrow m, congrArg (prod.fst (Y := R.line) ≫ ·) pc, ?_⟩
  erw [Category.assoc, narrow_dst]
  apply prod.hom_ext
  · change prod.fst ≫ (c ≫ s'.project) ≫ base Y' =
      prod.fst ≫ s.project ≫ base Y ≫ a.map
    erw [pc, Category.assoc, e₁]
  · exact congrArg (· ≫ v) rt

/-- A lift whose transition reduces to identity on the special fiber. -/
def Stays (D : Dial S) (dst : s.space ×ₛ R.line ⟶ Y.space) : Prop :=
  dst ≫ Y.map = (s.probe i D).dst ∧
  ∀ {A} (x : s.space A) (r : R.Coord A),
    s.job.t.app x = (0 : R.Coord A) → dst.app (x, r) = s.project.app x

def zero : s.space ⟶ s.space ×ₛ R.line where
  app x := (x, (0 : R.Coord _))
  naturality φ _ := Prod.ext rfl (map_zero (core.map _ φ).hom).symm

lemma zero_dst : s.zero ≫ (s.probe i D).dst = s.project ≫ Y.map := by
  refine prod.hom_ext rfl ?_
  have e : s.zero ≫ s.tweak i D = s.coord := by
    ext A x : 1
    change shift i (s.coord.app x) (_ * 0) = _
    rw [mul_zero, shift_zero]
  exact (congrArg (· ≫ v) e).trans s.over.symm

include m in
lemma stays [LiftAPI R.toGround]
    (h : s.Clear) (b : (f.baseJob O).Clean) (y : Y.Noble)
    (l : (s.probe i D').Lifts) : ∃ dst, s.Stays i D dst := by
  obtain ⟨d, ed⟩ := l
  have e : s.zero ≫ d = s.project :=
    y.unique b h.clean (Job.away_of_t _ _ _ rfl)
      (by erw [Category.assoc, ed, zero_dst]) rfl
  refine ⟨s.narrow m ≫ d, ?_, ?_⟩
  · erw [Category.assoc, ed, narrow_dst]
  · intro A x r hx
    change d.app (x, m.r (s.job.t.app x) * r) = _
    rw [hx, m.r_zero, zero_mul]
    exact congrArg (fun j => j.app x) e

end Scope

namespace Telescope

variable (t : Telescope f) (T : Trait S) (N : Precision S)

def kit : f.Kit := fun _ _ =>
  ⟨fun Y m => (Finset.univ : Finset (Key S)).toList.map
    fun i => (t.scope Y i).probe i (Dial.soft T N f m)⟩

variable {h : 0 < (O.level:ℕ∞)} {h' : 0 < (O'.level:ℕ∞)}

lemma mem {m} {p : Probe Y} : p ∈ (t.kit T N O h).probes Y m ↔
    ∃ i, (t.scope Y i).probe i (Dial.soft T N f m) = p := by
  simp only [kit, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]

lemma sim (o : O.Valid) (o' : O'.Valid) (a : O.Map O') (ha : a.e = 1) :
    (t.kit T N O h).Sim (t.kit T N O' h') (f.changeLayer a) := by
  intro Y' y'
  refine Eventually.of_forall fun m Y y g e => (eventually_gt_atTop m).mono ?_
  intro n l p hp
  obtain ⟨i, rfl⟩ := (t.mem ..).mp hp
  obtain ⟨c⟩ := Dial.closer T N f l
  exact .inl ⟨_, (t.mem ..).mpr ⟨i, rfl⟩,
    Scope.sim _ _ _ (t.clear i o y) (t.clear i o' y') a ha g e c⟩

variable [ChartedAPI R.k] [VistaAPI S] [TerrainAPI S]
    [FloatAPI R.toGround] [LandAPI S]

lemma works : (t.kit T N).Works T N where
  ready {O h} o := {
    toClean := f.base_clean o
    fine := by
      intro Y y
      refine Eventually.of_forall fun m p hp => ?_
      obtain ⟨i, rfl⟩ := (t.mem ..).mp hp
      exact Scope.fine _ _ _ (t.clear i o y)
    sim := by rw [← f.change_id]; exact t.sim T N o o _ rfl
  }
  sim := t.sim T N
  portal M _ _ y := by
    refine ⟨y, Eventually.of_forall fun m p hp => ?_⟩
    obtain ⟨i, rfl⟩ := (t.mem ..).mp hp
    let p := (t.scope (f.portal M) i).probe i (Dial.soft T N f m)
    exact ⟨prod.lift (p.src ≫ prod.fst) (p.dst ≫ prod.snd), rfl⟩

end Telescope
end Eiger.Round
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
