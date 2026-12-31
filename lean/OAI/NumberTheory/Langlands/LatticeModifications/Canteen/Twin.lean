module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Crossing
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Twin registers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel Sea

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R}

namespace Twin

def tag (c : Bool) : S.Entry → S.duo.Entry
  | ⟨.inl ⟨i, j⟩, x⟩ => ⟨.inl ⟨(c, i), j⟩, x⟩
  | ⟨.inr i, x⟩ => ⟨.inr (c, i), x⟩

lemma divided (c : Bool) (i : S.Entry) : (tag c i).Divided ↔ i.Divided := by
  rcases i with ⟨(j|j), x⟩ <;> rfl

def code (c : Bool) (i : S.Rung) : S.duo.Rung :=
  ⟨tag c i.val, (divided c i.val).mpr i.2⟩

def decodeTag : S.duo.Rung → Bool × S.Rung
  | ⟨⟨.inl ⟨(c, i), j⟩, x⟩, h⟩ => (c, ⟨⟨.inl ⟨i, j⟩, x⟩, h⟩)
  | ⟨⟨.inr (c, i), x⟩, h⟩ => (c, ⟨⟨.inr i, x⟩, h⟩)

variable (S)

def socket : S.Rung ⊕ S.Rung ≃ S.duo.Rung where
  toFun := Sum.elim (code false) (code true)
  invFun i := match decodeTag i with | (false, j) => .inl j | (true, j) => .inr j
  left_inv := by
    rintro (⟨⟨(_|_), _⟩, _⟩|⟨⟨(_|_), _⟩, _⟩) <;> rfl
  right_inv := by rintro ⟨⟨(⟨⟨(_|_), _⟩, _⟩ | ⟨(_|_), _⟩), _⟩, _⟩ <;> rfl

def pick (c : Bool) : R.meadow S.duo.Rung ⟶ R.meadow S.Rung :=
  Ground.meadow.reindex (code c)

def fold : River S.duo ⟶ @Bay R S :=
  prod.lift (prod.map (𝟙 _) (pick S false)) (prod.snd ≫ pick S true)

instance : IsIso (fold S) := by
  refine (Space.isIso_iff_bijective _).mpr (fun A => ⟨?_, ?_⟩)
  · intro x y h
    refine Prod.ext (congrArg (fun z => z.1.1) h)
      (funext ((socket S).surjective.forall.mpr ?_))
    rintro (i|i)
    · exact congrArg (fun z => z.1.2 i) h
    · exact congrArg (fun z => z.2 i) h
  · intro z
    exact ⟨(z.1.1, Sum.elim z.1.2 z.2 ∘ (socket S).symm),
      Prod.ext (Prod.ext rfl (funext fun i => congrArg (Sum.elim z.1.2 z.2)
        ((socket S).symm_apply_apply (.inl i))))
        (funext fun i => congrArg (Sum.elim z.1.2 z.2) ((socket S).symm_apply_apply (.inr i)))⟩

lemma fold_origin : spring S.duo ≫ fold S = @buoy R S := rfl

def codes : (Unit ⊕ S.Rung) ⊕ S.Rung ≃ Unit ⊕ S.duo.Rung :=
  (Equiv.sumAssoc ..).trans (Equiv.sumCongr (Equiv.refl _) (socket S))

lemma fold_words : fold S ≫ R.words (codes S) = R.heading (𝟙 _) := by
  refine hom_ext fun _ z => funext ((codes S).surjective.forall.mpr fun i => ?_)
  rw [Space.comp_app, Ground.words_app]
  rcases i with (_|_) | _ <;> rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [R.Basis]

lemma fold_chart :
    (crate (R.stream _) (R.meadowOp _)).chain (flatOp (fold S)) =
      R.stream _ := by
  rw [crate, R.words_chart (codes S),
    R.chart_comp (R.words_open _) (.of_isIso (fold S)), fold_words, Ground.stream,
    R.meadow_chart_id, R.river_heading (.of_isIso _)]

end Twin

section

variable {k : Type} [Field k] (X : Space k)

lemma fstIso : IsIso (prod.fst (X := X) (Y := pt k)) :=
  ⟨prod.lift (𝟙 _) (toPt _), rfl, rfl⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
    [Good (pt k)] [FlatBasic k] [Slick k]

lemma bare_sea [Good X] (x : AbsOp X) :
    etPull prod.fst (sea x) = sea (crate x (Payload.bare k).op) := by
  have s : IsPullback prod.snd prod.fst (𝟙 (pt k)) (toPt X) := (prod.isPullback ..).flip
  have i := (BSmooth.iso (𝟙 (pt k))).flat
  change _ = sea (x.chain ((Op.unit _).base s))
  rw [← flatOp_id, flatOp_base i, climb _ _ (i.rep.base s)]

end

open Shape

local instance {A : R.Alg} {l : ℕ∞} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    {P : Layer S.duo} [NeZero P.level] {b : Badge S (baseAlg R.k)}
    {b' : Badge S.duo (baseAlg R.k)}

def Oblique (b : Badge S (baseAlg R.k)) (c : Fork P b') : Prop :=
  ∀ {A} (x : c.comb.X A), c.comb.W.app x = (earth _ _).app () →
    let y := c.comb.base.app x
    let z := c.comb.z.app x
    let a := (riser (b.low P.level)).app ((Twin.pick S false).app z)
    side false y = a ∧ side true y = a *
      (S.reedRise P.level).app ((Twin.pick S true).app z)

variable [ChartChow R.k] [Good (pt R.k)] {X' : Farm P}
  {c : Fork P b'} {W' : X'.Skiff (Payload.bare _)} {y' : P.space (baseAlg R.k)}

namespace Ride

variable (r : Ride c W' y')

def bay : r.p.T ×ₛ pt R.k ⟶ @Bay R S :=
  prod.fst ≫ r.p.aim ≫ Twin.fold S

def lane : Lane S X'.space :=
  ⟨_, r.keel ≫ r.bay, r.B.table⟩

lemma origin :
    IsPullback (prod.lift (here r.p.site) (𝟙 _)) (𝟙 _) r.bay (@buoy R S) := by
  have := fstIso r.p.T
  have e : IsPullback (spring S.duo) (𝟙 _) (Twin.fold S) (@buoy R S) :=
    .of_vert_isIso_mono ⟨Twin.fold_origin S⟩
  have f : IsPullback (prod.lift (here r.p.site) (𝟙 _)) (𝟙 _) prod.fst (here r.p.site) :=
    .of_vert_isIso_mono ⟨rfl⟩
  exact f.paste_vert (r.pocket.unique.flip.paste_vert e)

lemma lane_joint (h : Oblique b c) : Stitch.Joint W'.base b (bpt (here y')) r.lane := by
  have both {A} (y : r.B.P A) := h (r.cursor.app y)
    (by rw [← Space.comp_app, r.wing]; rfl)
  simp only [← Space.comp_app, r.raw, r.position] at both
  refine ⟨r.time, fun x ex => ?_, fun y => (both y).1, fun y => (both y).2⟩
  apply r.through
  have mono := (OpenImm.of_isIso (Twin.fold S)).pt.injective
  apply mono
  erw [← ptMap_comp, ← bpt_comp, Twin.fold_origin]
  exact ex

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [ECyAPI R.k] [QPFlatAPI R.k] [FlatAPI R.k] [Slick R.k]
  [BrookeAPI R.duo] [RunAPI S.duo] [ChowPointAPI R.k]
  {U : Set (R.meadow S.Rung).Pt}

lemma cabin_bay (op : IsOpen U) (dense : Dense U) :
    PQPChart r.bay ∧
      Cabin (ptMap r.bay ⁻¹' reach U) (S.dim + S.dim + 1)
        (etPull r.bay (tide (R := R) S)) r.keel r.z := by
  have := fstIso r.p.T
  have d := draft_bay op dense
  have a := r.pocket.tChart
  have t := a.domain.prod (PerfectQP.pt R.p)
  have f := streamQP (R := R) S.duo.Rung
  have := a.good
  have := d.pqp.good
  have := f.good
  have e₁ : Etale (prod.fst (X := r.p.T) (Y := pt R.k)) :=
    (OpenImm.of_isIso _).etale
  have e₃ := (OpenImm.of_isIso (Twin.fold S)).etale
  have e : Etale r.bay := e₁.comp (a.etale.comp e₃)
  refine ⟨⟨t, e⟩, ?_⟩
  have k := r.cabin
  rw [show (Payload.bare R.duo.k).dim = 0 from rfl, Nat.cast_zero, add_zero,
    dim_duo, Nat.cast_add] at k
  have q : etPull r.bay (tide (R := R) S) =
      sea (crate r.p.source (Payload.bare _).op) := by
    rw [bay, tide, etPull_comp t a.domain d.pqp e₁ (a.etale.comp e₃),
      etPull_comp a.domain f d.pqp a.etale e₃,
      ← climb _ _ (.of_good _), Twin.fold_chart, ← climb _ _ (.of_good _), bare_sea]
    rfl
  rw [q]
  refine k.narrow (d.etale t e) ?_
  have s : r.bay ≫ bell = prod.fst ≫ r.p.base ≫ P.t := by
    change prod.fst ≫ r.p.cut ≫ (r.p.localize ≫ c.comb.inc) ≫ prod.fst = _
    rw [r.pocket.localizes]; rfl
  simp only [reach, Pocket.pass, Layer.generic, Set.preimage_inter, ← Set.preimage_comp,
    ← ptMap_comp', s]
  exact Set.inter_subset_left

end Ride

variable {O : Layer S} {f : Fan S} {j : f.Jib}
    {X : Farm O} {W : X.Skiff f.yachtLoad} {y : O.space (baseAlg R.k)}
    {u : Fire X} {u' : Fire X'} {x : EPicR X.special.gd} {x' : EPicR X'.special.gd}
    (h : Stitch j W.base W'.base W.view b (bpt (here y)) (bpt (here y')) u u' x x')

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [ECyAPI R.k] [QPFlatAPI R.k] [FlatAPI R.k] [Slick R.k]
  [BrookeAPI R.duo] [RunAPI S.duo] [ChowPointAPI R.k]
  [ChernAPI R.k] [CycleAPI R.k] [TotalChowAPI R.k] [CarrierAPI R.k]

lemma joint {U : Set (R.meadow S.Rung).Pt} (op : IsOpen U) (d : Dense U)
    (hb : Oblique b c) (hw : W'.Valid) {q} (dr : Draft c W' u' x' y' q) :
    ∃ l : Lane S X'.space,
      Stitch.Joint W'.base b (bpt (here y')) l ∧
      Seated (S.dim+S.dim) (reach U) (tide (R := R) S) (@buoy R S) h.coefficient l.a
        (u'.mark.pull l.g) (h.v'.mark.pull l.g) q := by
  obtain ⟨r, e⟩ := Ride.exists_bearing hw dr h.bill'
  obtain ⟨a, k⟩ := r.cabin_bay op d
  refine ⟨r.lane, r.lane_joint hb, ?_, _, _, _, r.keel, r.z, a, r.origin, rfl,
    by rwa [Nat.cast_add], ?_⟩
  · rw [Mark.pull_zeros, range_bpt]
    intro z hz
    change ptMap (r.B.aim ≫ Twin.fold S) z = bpt (@buoy R S)
    erw [ptMap_comp, e.stay hz, ← bpt_comp, Twin.fold_origin]
  · have n := e.charge
    rw [show (Payload.bare R.duo.k).dim = 0 from rfl, add_zero, dim_duo, map_smul, send_issue] at n
    exact n

include h in
lemma twin [NeZero O.level] [BrookeAPI R] [RunAPI S] [TouchAPI R.k]
    [Well.Inputs R.k] [EulerOnAPI R.k]
    (hj : j.Running f.yachtOp) {c₀ : Fork O b}
    (up : Upright c₀) (ob : Oblique b c)
    (hw : W.Valid) (hw' : W'.Valid) {q q'}
    (d : Draft c₀ W u x y q) (d' : Draft c W' u' x' y' q') : q' = q := by
  obtain ⟨U, a⟩ := hj.exists_regular
  obtain ⟨_, t, s⟩ := central h hj.proper a up hw d
  obtain ⟨_, t', s'⟩ := joint h a.op a.dense ob hw' d'
  have p := (draft_bay a.op a.dense).pqp
  refine h.agree t t' hw.fertile.good.toRegular a.nz ?_ p s s'
  apply ClosedImm.of_comp _ p.qcSepScheme.separated
  exact ClosedImm.of_isIso (𝟙 _)

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
