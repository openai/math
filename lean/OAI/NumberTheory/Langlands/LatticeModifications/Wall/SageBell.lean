module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire.Knot

/-!
# Interchange without weight or pressure inputs

For Cyclic.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Shape.Rattle
noncomputable section

section
variable {R : Roster} {S : Shape R} {r : S.Rattle}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (Space.pt R.k)] [ChartChow R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E] [Crossing R.p R.k R.n R.E]
  [FlashAPI R] [ChartedAPI R.k] [BlowupAPI]
  {A : Ordnance S} {o : r.Spark A}

/-- Exchange by a single Bonfire, with incidence specialization and marked
reading at arbitrarily high levels on its own comparison rolls. The result
encodes action with bounded supports in either direction (use either
orientation of the exchange setup). Take `h` to be `r.match_castOrd A`. -/
theorem Shape.Rattle.Bonfire.chime (b : r.Bonfire o)
    {B : Ordnance r.dst} (h : r.Match A B)
    (z : r.Hot) (a : ℕ) :
    b.f.Speed ∧
    ∀ᶠ t : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      MarkRange z.outWord a t m ∧ MarkRange z.inWord a t m ∧
      ∀ᶠ l' : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
        ∃ (k : S.Fits m l) (k' : r.dst.Fits m l')
          (pos : 1 ≤ l') (ok : l'+3 ≤ l),
          letI : NeZero l := ⟨by omega⟩
          (b.roll h pos ok).Fair b.f ∧
          (b.roll h pos ok).Flash b.f k k' := by
  refine ⟨b.speed, ?_⟩
  filter_upwards [z.markers a] with t ht
  filter_upwards [ht, b.ok.fair_fits h] with m hm hf
  refine ⟨hm.1,hm.2,?_⟩
  filter_upwards [hf, eventually_ge_atTop 1] with l' hl' pos
  filter_upwards [hl', eventually_ge_atTop (l'+3), eventually_ge_atTop (R.n+3)]
    with l hl ok big
  have fair := b.fair h pos ok big
  have : NeZero l := ⟨by omega⟩
  exact ⟨hl.1,hl.2.1,pos,ok,fair,fair.flash b.ship ..⟩

end

/-- An exchange in context. Orientation: yx to xy for the action. -/
structure CyclicBell (G : Ground) where
  a : TipData G.n G.E
  neutral : Neutral G.σ (a.pre ++ a.x :: a.y :: a.post)

abbrev pew (G : Ground) : Roster where
  toGround := G
  I := Unit

namespace CyclicBell

variable {G : Ground} (b : CyclicBell G)

abbrev shape : Shape (pew G) where
  profile _ := ⟨b.a.pre ++ b.a.x :: b.a.y :: b.a.post,0,Fin.elim0⟩
  neutral _ := b.neutral

abbrev r : b.shape.Rattle where
  tip _ := {
    dstWord := b.a.pre ++ b.a.y :: b.a.x :: b.a.post
    info := some b.a
    plain h := (Option.some_ne_none _ h).elim
    src h := by cases Option.some.inj h; rfl
    tgt h := by cases Option.some.inj h; rfl }

abbrev z : b.r.Hot := ⟨(),b.a,rfl⟩
abbrev i := b.r.left b.z.h
abbrev j := b.r.right b.z.h

lemma seating (R : Roster) : Nonempty (Setting R) := by
  classical
  have alg : MeasureTheory.IsSetAlgebra (Set.univ : Set (Set Unit)) := by
    constructor <;> simp
  refine ⟨{
    D := Unit
    plaques := {
      large := Set.univ
      small := Set.univ
      alg := alg
      ring := alg.isSetRing
      sub := subset_rfl
      mono := by simp
      trans := by simp
      trans_small := by simp
      smooth _ := Eventually.of_forall fun _ => rfl
      μ s := if () ∈ s then 1 else 0
      nonneg _ := by split <;> norm_num
      total := by simp
      add := ?_
      invariant _ _ := rfl }
  }⟩
  intros s t _ _ h
  by_cases e : () ∈ s
  · simp [e, Set.disjoint_left.mp h e]
  · simp [e]

open Polynomial

structure Struck (T : Trait b.shape) (L : ℕ) : Prop where
  pos : 0 < L
  x : X ^ L ∣ T.q b.i
  y : X ^ L ∣ T.q b.j
  distinct : (T.q b.i).coeff L ≠ (T.q b.j).coeff L

abbrev o (A : Ordnance b.shape) (L : ℕ) : b.r.Spark A := ⟨fun _ => L⟩

/-- Nonvacuity: Bonfire for Cyclic. Thus apply chime with b.z. -/
theorem ring_out [BodyAPI (pew G)] [BonfireAPI (pew G)]
    (T : Trait b.shape) (L : ℕ) (s : b.Struck T L)
    (N : Precision b.shape) (ni : N b.i = none) (nj : N b.j = none)
    {d : ℝ} (hd : 0 < d) :
    ∃ A : Ordnance b.shape, A.T = T ∧ A.N = N ∧ A.depth = d ∧
      Nonempty (b.r.Bonfire (b.o A L)) := by
  obtain ⟨D⟩ := seating (pew G)
  obtain ⟨m,hm⟩ := Shape.eventually_ordHigh.mp (BodyAPI.body b.shape)
  let A : Ordnance b.shape := ⟨D,T,N,m,d,hd⟩
  refine ⟨A,rfl,rfl,rfl,BonfireAPI.exists_bonfire _ _ (hm A le_rfl) _ ?_⟩
  constructor
  all_goals
    rintro ⟨⟩ a h
    cases Option.some.inj h
  · exact s.pos
  · exact s.x
  · exact s.y
  · exact s.distinct
  · exact fun n h => by cases ni.symm.trans h
  · exact fun n h => by cases nj.symm.trans h

/-- Example trait: distinct positive monomial depths. -/
theorem ding :
    ∃ (n : b.shape.Panel → ℕ) (T : Trait b.shape) (L : ℕ),
      Function.Injective n ∧ (∀ k, 0 < n k ∧ T.q k = X ^ n k) ∧ b.Struck T L := by
  let n := fun k => ((Fintype.equivFin b.shape.Panel) k).val + 1
  let T : Trait b.shape := ⟨fun k => X ^ n k, by simp [n]⟩
  have inj : Function.Injective n := fun _ _ h =>
    (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj h))
  refine ⟨n,T,min (n b.i) (n b.j),inj,
    fun k => ⟨Nat.succ_pos _,rfl⟩, lt_min (Nat.succ_pos _) (Nat.succ_pos _),
    pow_dvd_pow _ (min_le_left ..), pow_dvd_pow _ (min_le_right ..), ?_⟩
  have h := inj.ne (show b.i ≠ b.j from b.r.left_ne_right b.z.h)
  obtain a|a := le_total (n b.i) (n b.j)
  · simp [T,min_eq_left a,coeff_X_pow,h]
  · simp [T,min_eq_right a,coeff_X_pow,h.symm]

end CyclicBell

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
