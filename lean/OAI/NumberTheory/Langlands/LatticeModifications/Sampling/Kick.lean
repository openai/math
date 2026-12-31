module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.RiderCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Vane
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Rudder
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Meter.Turn

/-! # Preparing a kick for a turn -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}

variable [NeZero O.level]
open Filter Topology

section
omit [MulAction R.JAll X]

structure Nudged {i : Fin d} (a : Pulse H i.isLt.le)
    (x : Rider W ct ℓ a.toFace) (y : ℕ → Rider W ct ℓ a.toFace) : Prop where
  mark : x.Marked i
  off : ¬ x.Marked (i.val+1)
  reach : ptMap Y.spIncl (point x.root.pt ⊥) ∈ a.reach
  root n : (y n).root = x.root
  red n : (y n).red = x.red
  knits n : x.Knits (y n)
  fixed n e : e ≠ some (.inr a.vane) → (y n).val (a.coords e) = x.val (a.coords e)
  varied : Tendsto (fun n => ‖(y n).val (a.extra a.vane) - x.val (a.extra a.vane)‖) atTop (𝓝 1)

inductive GustCase (i : Fin d) : {p : Face H} → (ℕ → Rider W ct ℓ p) → Prop
| last {p} {y : ℕ → Rider W ct ℓ p}
        (hi : i.val + 1 = d) (lt : ∀ n, (y n).sight i < 1) : GustCase i y
| nudge {a : Pulse H i.isLt.le} {x} {y : ℕ → Rider W ct ℓ a.toFace}
        (nudge : Nudged (i := i) a x y) : GustCase i y


/-- Sequence for accessing a moving proper curve. -/
structure Kick (u : X → ℝ) (m : ℝ) (i : Fin d) (t : Fin d → ℝ) (k : ℝ)
    {p : Face H} (y : ℕ → Rider W ct ℓ p) : Prop where
  gust : GustCase i y
  low n : u (y n).site < m
  upper (ε) : k < ε → ∀ᶠ n in atTop, u (y n).site < ε
  sees n : (y n).Sees t
  slack n j : j < i → (y n).sight j ≤ Real.exp (-t j) * (y n).sight i
  next : Tendsto (fun n => (y n).sight i) atTop (𝓝 1)

end

namespace Workshop

variable {c} (proper : H.Proper c)
         (pulsed : Pulsed B) (river : River H W ct ℓ u)
         (w : Workshop W ct P Z B N ℓ m u)
         {i : Fin d} {t} (ht : N.Level i.val t)
include proper ht river

lemma nudge (a : Pulse H i.isLt.le) (x : Rider W ct ℓ a.toFace)
    (hx : ptMap Y.spIncl (point x.root.pt ⊥) ∈ a.reach)
    (low : u x.site < m) (sees : x.Sees t) (off : ¬ x.Marked (i.val+1)) :
    ∃ y, Kick u m i t (u x.site) (p := a.toFace) (W := W) (ct := ct) (ℓ := ℓ) y := by
  obtain ⟨δ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose v lo hi using fun n =>
    BLine.exists_norm_between F.K (Real.exp_pos (-(δ n))).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pos n)))

  choose y l root red knits fixed varied using fun n =>
    a.poke river (x := x) (lt_min low (lt_add_of_pos_right (u x.site) (pos n))) a.vane (hi n)
  have s n : (y n).Sees t := (y n).sees ht fun j hj => by
    have e : (y n).sight j = x.sight j :=
      congrArg _ (fixed n (some (.inl ⟨j,hj⟩)) (by simp))
    exact e.trans_le (sees j)
  have one n : (y n).sight i = 1 := by
    refine ((y n).one i).eq_or_lt.resolve_right fun h => off ?_
    have m := ((y n).next proper ((y n).mark proper ht (s n))).mpr h
    simpa [Rider.Marked,root] using m
  refine ⟨y,.nudge ⟨x.mark proper ht sees,off,hx,root,red,knits,fixed,?_⟩,
    fun n => (lt_min_iff.mp (l n)).1,?_,s,
    fun n j _ => by rw [one,mul_one]; exact s n j,by simp [one]⟩
  · simp_rw [varied]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim.neg.rexp) tendsto_const_nhds
      (fun n => (lo n).le) (fun n => (hi n).le)
  · intro ε h
    filter_upwards [(lim.const_add _).eventually (gt_mem_nhds (by simpa using h))]
      with n g using (lt_min_iff.mp (l n)).2.trans g

include pulsed w

lemma kick {x k} (h : (glass B ct W ℓ).Start (fun g => u g.site) m i t x k) :
    ∃ p ∈ B, ∃ y : ℕ → Rider W ct ℓ p, Kick u m i t k y := by
  rcases h.size with ⟨last,lt⟩|⟨g,rfl,one⟩
  case inr =>
    obtain ⟨p,hp,x,e,r⟩ := w.mount g (h.low 0)
    have low : u x.site < m := e ▸ h.low 0
    have sees : x.Sees t := fun j => r ▸ h.pass 0 j
    have mark := x.mark proper ht sees
    obtain ⟨a,ha,g⟩ := pulsed i.val i.isLt _ mark
    obtain ⟨y,f,s⟩ := x.toFace a.toFace (a.belongs g)
    have v : k = u y.site := tendsto_nhds_unique h.limit (by rw [f,e]; exact tendsto_const_nhds)
    rw [v]
    refine ⟨_,ha,nudge proper river ht a y (by rwa [s]) (f ▸ low)
      ((w.twins hp ha low f).pass ht sees) ?_⟩
    suffices ¬ x.Marked (i.val+1) by simpa [Rider.Marked,s] using this
    rw [x.next proper mark,r]; exact one.ge.not_gt
  let G n (p : B) := ∃ y : Rider W ct ℓ p.val, y.site = (x n).site ∧ y.sight = (x n).read
  have g n : ∃ p, G n p := by
    obtain ⟨p,hp,hy⟩ := w.mount (x n) (h.low n)
    exact ⟨⟨p,hp⟩,hy⟩
  have := w.finite.to_subtype
  obtain ⟨p,hp⟩ : ∃ p, ∃ᶠ n in atTop, G n p :=
    frequently_exists.mp (Eventually.of_forall g).frequently
  choose f le y e r using show ∀ n : ℕ, ∃ m ≥ n, G m p from
    fun n => (hp.and_eventually (eventually_ge_atTop n)).mono (fun _ => And.symm) |>.exists
  have tf := tendsto_atTop_mono le tendsto_id
  refine ⟨p.val,p.property,y,.last last (fun n => r n ▸ lt _),fun n => e n ▸ h.low _,?_,
    fun n j => r n ▸ h.pass _ j,fun n => by rw [r]; exact h.slack _,?_⟩
  · intro ε g
    simp_rw [e]
    exact (h.limit.comp tf).eventually (gt_mem_nhds g)
  · simp_rw [r]; exact h.next.comp tf

end Workshop
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
