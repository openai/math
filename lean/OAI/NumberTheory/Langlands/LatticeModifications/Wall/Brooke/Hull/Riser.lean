module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cargo

/-!
# Unramified hull base change
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke.Hull

variable {R : Roster} {S : Shape R}
variable {O : Layer S}

variable {O' : Layer S} {A : Hull O} {B : Hull O'}

/-- Base change of hull. -/
structure Riser (f : O'.Map O) (B : Hull O') (A : Hull O) where
  map : B.X ⟶ A.X
  sp : B.F ⟶ A.F
  total : IsPullback B.base map f.map A.base
  special : IsPullback B.sp sp f.sp A.sp
  comm : B.i ≫ map = sp ≫ A.i

namespace Riser

variable {f : O'.Map O} (r : Riser f B A)

lemma cube (he : f.e = 1) : IsPullback r.sp B.i A.i r.map :=
  .of_right (by
    rw [← r.special.w, ← r.total.w]
    exact (B.pb.paste_horiz (sp_pull f he).flip)) r.comm.symm A.pb

lemma clock (he : f.e = 1) : r.map ≫ A.base ≫ O.t = B.base ≫ O'.t := by
  rw [← Category.assoc, ← r.total.w, Category.assoc, t_comm f he]

lemma generic (he : f.e = 1) : ptMap r.map ⁻¹' A.generic = B.generic := by
  ext x
  simp only [Set.mem_preimage,Hull.generic,Layer.generic, ← ptMap_comp,Category.assoc,r.clock he]

variable [ChowBM R.k] [Biv (Space R.k)]

abbrev quay (f : O'.Map O) (P : Payload R.k) :
    Riser f (quay O' P) (quay O P) where
  map := cross P f.map
  sp := cross P f.sp
  total := cross_pb ..
  special := cross_pb ..
  comm := rfl

variable {P : Payload R.k} {p : A.X ⟶ Quay O P}

lemma obtain_pair (hp : p ≫ prod.fst .. = A.base) :
    ∃ q : B.X ⟶ Quay O' P, q ≫ prod.fst .. = B.base ∧
      IsPullback q r.map (cross P f.map) p := by
  have s := cross_pb P f.map
  obtain ⟨q,hq,w⟩ := s.exists_lift B.base (r.map ≫ p) (by rw [Category.assoc,hp,r.total.w])
  exact ⟨q,hq,.of_right (by rw [hq,hp]; exact r.total) w s⟩

variable [ChartChow R.k] [Good (pt R.k)]
variable [NeZero O.level] [NeZero O'.level]

variable [Sound R] [ChartDimAPI R.k]
variable [MiniEtaleAPI R.k]

variable (he : f.e = 1) (ho : O'.Valid)
variable {q : B.X ⟶ Quay O' P}
variable (hq : q ≫ prod.fst .. = B.base)
variable (t : IsPullback q r.map (cross P f.map) p)

include he ho hq t

lemma full (h : A.Full p) : B.Full q where
  layer := ho
  charted := ho.charted.pullback h.charted h.layer.charted r.total
  special := by
    have hd := (sp_square f h.layer ho).wide.dim r.special h.toGoodSize.fibre h.special
    rwa [← sub_d O O' P, sub_sub_cancel] at hd
  payload := h.payload
  proper := h.proper.base t.flip
  fst := hq
  iso := by
    rw [← (quay f P).generic he]
    exact h.iso.base t.flip

variable [Orientation R.k]

variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]

open Cup

lemma holds {z : ECy A.X (D O P + 1)} (h : A.Holds p z)
    {β : Op (S.forget f.le)} (hb : S.RiseOp f.le β) :
    B.Holds q ((Brooke.total f β).app r.total _ z) := by
  have h' := r.full he ho hq t h.toFull
  have v : (Brooke.total f β).Valid _ := (total_square f h.layer ho he).valid hb.degree

  have rule := v.rule (cross_pb P f.map) t (quay_charted h.layer h.payload)
    (quay_charted ho h.payload) h.charted h'.charted
  rw [Tether.app_congr _ _ r.total h.fst hq] at rule
  refine ⟨h', ?_⟩
  rw [← rule.push (quay_dim h.layer h.payload) (quay_dim ho h.payload)
    h.toFull.total_dim h'.total_dim (sub_dt ..) h.proper, h.norm,
    cargo_rise h.layer ho h.payload f he hb]

omit [ChowPointAPI R.k] in
lemma dry_eq (h : A.Full p) {β : Op (S.forget f.le)} (hb : S.RiseOp f.le β)
    (z : ECy A.X (D O P + 1)) :
    B.dry (D O' P) ((Brooke.total f β).app r.total _ z) =
      (f.spTether β).app r.special _ (A.dry _ z) := by
  have h' := r.full he ho hq t h
  have v : (Brooke.total f β).Valid _ := (total_square f h.layer ho he).valid hb.degree
  have rule := v.rule r.total (r.cube he).flip
    h.charted h'.charted h.toGoodSize.fibre h'.toGoodSize.fibre
  rw [total_sp f β _ r.special A.pb.w.symm B.pb.w.symm] at rule
  rw [dry, dry, ← rule.comm h.total_dim h'.total_dim h.special h'.special
    (sub_dt ..) (sub_d ..) A.rep (A.degree _), op_base_tick (r.cube he) (r.clock he)]

end Riser

namespace Rise

variable {f : O'.Map O} {K : Space R.k}
variable {u : K ⟶ O'.sp} {v : K ⟶ A.F}
variable (s : IsPullback u v f.sp A.sp)

include s

def midI : K ⟶ Space.pb f.map A.base :=
  (pb.isPullback ..).lift (u ≫ O'.spIncl) (v ≫ A.i) (by
    rw [Category.assoc, Category.assoc, ← A.pb.w, ← Category.assoc v, ← s.w,
      Category.assoc]
    rfl)

lemma i_base : midI s ≫ pb.fst .. = u ≫ O'.spIncl := (pb.isPullback ..).lift_fst ..
lemma i_map : midI s ≫ pb.snd .. = v ≫ A.i := (pb.isPullback ..).lift_snd ..

abbrev mid : Hull O' where
  X := Space.pb f.map A.base
  F := K
  base := pb.fst ..
  sp := u
  i := midI s
  pb := .of_bot (by rw [i_map]; exact s.paste_vert A.pb)
    (i_base s).symm (pb.isPullback ..)

def rise : Riser f (mid s) A where
  map := pb.snd ..
  sp := v
  total := pb.isPullback ..
  special := s
  comm := i_map s

end Rise


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [Sound R] [ChartDimAPI R.k]
variable [Gauge R]
variable [ECyAPI R.k] [ChowPointAPI R.k]
variable [MiniEtaleAPI R.k]
variable [NeZero O.level]
variable {P : Payload R.k}

variable [NeZero O'.level]
variable {p : A.X ⟶ Quay O P} {p' : B.X ⟶ Quay O' P}

lemma Holds.travel {z : ECy A.X (D O P + 1)} {z' : ECy B.X (D O' P + 1)}
    (h : A.Holds p z) (h' : B.Holds p' z')
    (f : O'.Map O) (he : f.e = 1)
    {β : Op (S.forget f.le)} (hb : S.RiseOp f.le β)
    {g : B.X ⟶ A.X} (hg : g ≫ p = p' ≫ cross P f.map)
    {K : Space R.k} {u : K ⟶ O'.sp} {v : K ⟶ A.F}
    (s : IsPullback u v f.sp A.sp)
    (gap : B.F ⟶ K) (layer : gap ≫ u = B.sp)
    (comm : gap ≫ v ≫ A.i = B.i ≫ g) :
    PQPProper gap ∧ DimLE K (D O' P) ∧
      ECy.push gap (B.dry (D O' P) z') =
        (f.spTether β).app s _ (A.dry (D O P) z) := by
  let M := Rise.mid s
  let r := Rise.rise s
  obtain ⟨q,hq,t⟩ := r.obtain_pair h.fst
  have hm := r.holds he h'.layer hq t h hb
  obtain ⟨a,aq,ag⟩ := t.exists_lift p' g hg.symm

  have l : gap ≫ M.sp = B.sp := layer
  have ab : a ≫ M.base = B.base := by rw [← hq,← Category.assoc,aq,h'.fst]
  have e : gap ≫ M.i = B.i ≫ a := by
    apply r.total.hom_ext
    · rw [Category.assoc, ← M.pb.w, ← Category.assoc,l,
        Category.assoc,ab,B.pb.w]
    · rw [Category.assoc,r.comm,Category.assoc,ag]
      exact comm
  obtain ⟨hp,hh⟩ := h'.transmit hm aq l e
  exact ⟨hp, hm.special, hh.trans (r.dry_eq he h'.layer hq t h.toFull hb z)⟩

end Brooke.Hull
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
