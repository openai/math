module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet.Broadcast
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Market
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls

/-!
# Box fleets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D} {m : ℕ} (F : Family D) (T : Tape E B)

abbrev StageVertex (B : Book D) (m : ℕ) :=
  {i : B.I // (B.cluster i).val < m}

def into : StageVertex B m ↪ B.I := Function.Embedding.subtype _

namespace Tag

variable (t : Tag B m)

def sub : B.Sub (into (m := m)) where
  k := t.k
  i := ⟨_,lt_of_le_of_lt (Fin.le_def.mp (le_max_left (B.src t.k) _)) t.early⟩
  j := ⟨_,lt_of_le_of_lt (Fin.le_def.mp (le_max_right _ (B.dst t.k))) t.early⟩
  source := rfl
  target := rfl

include T in
theorem ne : t.sub.i ≠ t.sub.j := fun e => T.rep.distinct t.k (congrArg Subtype.val e)

def label : Label D (StageVertex B m) :=
  .edge _ _ (ne T t) (fun x => t.scale * B.f t.k x)
    (((T.rep.test t.k _ T.lo).mono (subset_univ _)).mul_left continuous_const (fun _ => t.nonneg))

end Tag

variable [Fintype B.I]

def Tape.vec (m : ℕ) {z} (hz : z ∈ B.zone) : Vec (StageVertex B m) :=
  ⟨fun i => z (B.cluster i), fun _ => lt_of_lt_of_le (T.rep.positive _) (hz.1 _)⟩


omit [Fintype B.I] in
include T in
theorem Tape.cd (k) {z} (hz : z ∈ B.zone) : Continuous (B.read k z) :=
  (T.rep.continuous k).comp_continuous (continuous_const.prodMk continuous_id')
    (fun _ => ⟨hz,trivial⟩)

theorem tag_quote (b : Broker F E) {z} (hz : z ∈ B.zone)
    (l : List (Tag B m)) (c : ℝ) :
    F.quote (T.vec m hz) (l.map (Tag.label T)) c =
      B.mean.expect (fun x => max (c - Fleet.sum (fun k => B.read k z) l x) 0) := by
  let v := T.vec m hz
  let W := E.atPrice v
  let p (t : Tag B m) : Probe D v :=
    ⟨_,_,_,Tag.ne T t,T.rep.test _ z hz⟩
  have d (t : Tag B m) : (Tag.label T t).i ≠ (Tag.label T t).j := Tag.ne T t
  rw [(b v).call]
  · have same : SameCalls W.mean B.mean (W.read <| p ·) (fun t => B.read t.k z) :=
      fun _ _ f c => (T.rep.calls z hz into (Tag.sub ∘ f) c).symm
    have val (t) (x) : value v W (Tag.label T t) x = t.scale * W.read (p t) x := by
      rw [value,spectra,ite_eq_right (d t)]
      exact integral_const_mul _ _
    symm
    refine same.symm.upgrade (fun _ => T.cd _ hz)
      (fun t => (b v).good.continuous (p t)) B.full W.full ?_ ?_
    · refine (continuous_const.sub ?_).max continuous_const
      induction l with
      | nil => exact continuous_const
      | cons t _ ih => exact (continuous_const.mul (T.cd t.k hz)).add ih
    · intro x y h
      refine congrArg (fun u => max (c-u) 0) ?_
      induction l with
      | nil => rfl
      | cons t _ ih =>
        exact congrArg₂ (· + ·) (((val t y).trans (congrArg _ (h t).symm)).symm) ih
  · intro q hq
    obtain ⟨t,-,rfl⟩ := List.mem_map.mp hq
    rw [Fits,zone,ite_eq_right (d t)]
    exact tsupport_mul_subset_right.trans (p t).test.support

/-- A widening family of boxes. -/
structure Camp (B : Book D) (m : ℕ) where
  N : Type
  u : Ultrafilter N
  w : N → Vec (StageVertex B m)
  wide : Tendsto w u atTop

namespace Camp

variable (C : Camp B m)

def fleet : Fleet B m where
  N := C.N
  u := C.u
  L n := Flag (F.field (C.w n))
  act _ p := F.act _ (Tag.label T p)
  st _ _ := F.stationary ..
  comm _ _ _ := F.commute ..

open Classical in
def rate : (C.fleet F T).Rates :=
  fun z j => F.cost (C.w j) (if h : z ∈ B.zone then T.vec m h else 1)

theorem at_rate {z} (hz : z ∈ B.zone) :
    C.rate F T z = fun j => F.cost (C.w j) (T.vec m hz) := by
  funext j; unfold rate; rw [dite_eq_left hz]

theorem ready (b : Broker F E) : (C.fleet F T).Ready (C.rate F T) := by
  intro z hz
  refine Fleet.quotes_of_limit (fun t => continuous_const.mul (T.cd t.k hz)) (fun l c => ?_)
  rw [C.at_rate F T hz, ← tag_quote F T b hz]
  refine ((F.tendsto_pay ..).comp C.wide).congr (fun i => ?_)
  erw [Function.comp_apply,Family.pay, F.acts_prod,List.map_map]; rfl


def Active : Prop :=
  ∃ o, (C.fleet F T).Broadcast T (C.rate F T) o

theorem zero : ∃ C : Camp B 0, C.Active F T := by
  let C : Camp B 0 := ⟨_,_,_,Build.wide⟩
  refine ⟨C, _, Fleet.broadcast_zero _ T _ (fun z hz => ?_)⟩
  rw [C.at_rate F T hz,C.at_rate F T T.lo,
    show T.vec 0 hz = T.vec 0 T.lo by ext i; exact (Nat.not_lt_zero _ i.property).elim]

end Camp
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
