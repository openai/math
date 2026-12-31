module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air

/-!
# Dropping and making invariant models
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

variable {M : Model O T} {m : ℕ}

section
variable [AirAPI S] [ClimateAPI S] [LinkAPI R.toGround]

lemma keeps (n : M.Nice) (s : M.Slack N m) (d : VDiv M.param.bare) :
    s.Keeps (VHeight.ofBare M.param d) := by
  have j := n.climate.joint (n.test s)
  have g := j.agree n.climate.toClean d
  let a := (vane T N M.jobLift m).link s.drift
  have e :
      VHeight.pull a.away (VHeight.ofDiv M.jobLift.job.param d) =
      VHeight.pull j.toFine.away (VHeight.ofDiv M.jobLift.job.param d) := by
    unfold VDiv.barePull at g
    exact (VHeight.ofDiv_pull ..).symm.trans
      ((congrArg (VHeight.ofDiv _) g).trans (VHeight.ofDiv_pull ..))
  intro A x c b hb hx hy
  exact congrFun (congrFun e A) ⟨⟨(x,c),b,hb⟩,hx⟩

variable [HeightTransportAPI R.k]

lemma drops (n : M.Nice) (s : M.Slack N m) (d : VDiv M.param.bare) :
    ∃ h : VHeight (O.param T), Layer.Keeps N m h ∧
      h.over M.map = -VHeight.ofBare M.param d := by
  have t : (O.param T).Transport M.map :=
    n.proper.transport n.charted n.layer.charted n.noble.iso
  obtain ⟨h,he⟩ := t.surjective (-VHeight.ofBare M.param d)
  refine ⟨h, ?_, he⟩
  intro A x c b hb hx hy
  obtain ⟨z,rfl⟩ := (t A x hx).exists
  let w := s.lift z c b hb
  have e : M.map.app w = _ := s.over z c b hb
  have ne : (O.param T).val (M.map.app w) ≠ 0 := e.symm ▸ hy
  have hw : h.over M.map A ⟨z,hx⟩ = h.over M.map A ⟨w,ne⟩ := by
    change h.over M.map = _ at he
    rw [he]
    exact congrArg Neg.neg (keeps n s d A z c b hb hx ne)
  exact hw.trans (congrArg (h A) (Subtype.ext e))

lemma drops_model [HeightModelAPI R.k] (n : M.Nice) (s : M.Slack N m)
    (L : VLine M.param.bare) (a : RelAmple M.map L.line.val) :
    ∃ h : VHeight (O.param T), Layer.Keeps N m h ∧
      h.over M.map = -VHeight.ofBare M.param L.div ∧ h.Verdant ∧ h.IsModel M.map := by
  obtain ⟨h,k,e⟩ := drops n s L.div
  have p : (h.over M.map).Polarized M.map := by
    refine ⟨1,L,one_pos,?_,a⟩
    rw [one_smul,e]
    exact (neg_neg _).symm
  refine ⟨h,k,e,p.verdant n.layer.charted n.charted n.proper n.noble.iso,
    n.charted, n.normal, n.proper, n.noble.iso, ?_, p⟩
  exact M.jobLift.nz ▸ n.noble.dense

end

section

variable [AirAPI S] [HeightModelAPI R.k]

lemma invariant_steps (n : M.Nice) (s : M.Slack N m)
    {h : VHeight M.param} (k : s.Keeps h)
    {Z : O.job.Lift} (z : Z.Noble)
    {f : Z.space ⟶ M.space} (e : f ≫ M.map = Z.map) (y : h.IsModel f) :
    Steps T N Z := by
  have c := n.layer.fleet_ready T N
  obtain ⟨r,a,b⟩ := ((c.fine z).and (eventually_ge_atTop m)).exists
  let P := vane T N Z r
  let B := vane T N M.jobLift m
  have p : P.Fine := a P (List.mem_singleton_self _)
  have t : P.To B (𝟙 _) f := vane_to T N m (.refl _) rfl e b
  obtain ⟨i,u,v⟩ := t
  let g := i ≫ s.drift
  have eg : g ≫ M.map = P.dst := by
    rw [show g = _ from rfl, Category.assoc,s.drift_map]
    exact v
  have away : P.job.param.Away M.param g := Job.away_of_t _ M.jobLift.job _ (by
    change g ≫ M.map ≫ O.t = _
    rw [← Category.assoc,eg,p.t])
  have src : P.job.param.Away (M.param.over f) P.src := Job.away_of_t _
    (⟨_, f ≫ M.map ≫ O.t⟩ : Job R.toGround) _ (by
      change P.src ≫ f ≫ M.map ≫ O.t = _
      rw [← Category.assoc f,e])
  have ke : VHeight.pull src (h.over f) = VHeight.pull away h := by
    funext A w
    have eq : B.src.app (i.app w.1) = f.app (P.src.app w.1) :=
      congrArg (·.app w.1) u
    have nz : M.param.val (B.src.app (i.app w.1)) ≠ 0 := by
      rw [eq]; exact src.ne A w.2
    refine Eq.trans ?_ (k A _ _ _ (i.app w.1).fits nz (away.ne A w.2))
    exact congrArg (h A) (Subtype.ext eq.symm)
  obtain ⟨j,hj⟩ := (y.lift n.charted p.charted p.normal p.dense away
    (ke ▸ y.polarized.represented.pull src)).exists
  refine ⟨r,j,?_⟩
  change j ≫ Z.map = P.dst
  rw [← e, ← Category.assoc,hj,eg]

lemma make [LiftAPI R.toGround] (n : M.Nice) (s : M.Slack N m)
    {h : VHeight M.param} (v : h.Verdant) (k : s.Keeps h) :
    ∃ Y : Model O T, Y.Nice ∧ Y.Loose N ∧
      ∃ a : Y.Map M, a.layer = Layer.Map.refl O ∧
        Y.act.Equivariant M.act a.map ∧ h.IsModel a.map := by
  have ex : ∃ (Z : O.job.Lift) (f : Z.space ⟶ M.space),
      Z.Noble ∧ f ≫ M.map = Z.map ∧ h.IsModel f := by
    obtain ⟨W,f,y⟩ := v.model n.charted n.normal n.noble.dense
    let Y : M.jobLift.job.Lift := ⟨_, f⟩
    refine ⟨M.jobLift.trans Y,f,
      n.noble.trans (n.layer.fleet_ready T N).toClean ?_, rfl, y⟩
    obtain ⟨_,L,_,_,a⟩ := y.polarized
    exact ⟨⟨y.charted, y.normal, Y.nz.symm ▸ y.dense⟩, y.proper,y.iso,L,a⟩
  obtain ⟨Z,f,z,e,y⟩ := ex
  obtain ⟨Y,eq,b,l⟩ := n.layer.model (aloft_iff.mpr ⟨z,invariant_steps n s k z e y⟩)
  subst Z
  obtain ⟨c,a,rfl,o⟩ := b.toValid.exists_map n.toValid (f := .refl O) rfl e
  exact ⟨Y,b,l,a,o,c,y⟩

end
end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
