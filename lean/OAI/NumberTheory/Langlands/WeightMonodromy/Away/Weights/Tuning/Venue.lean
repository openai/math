module

public import OAI.NumberTheory.Langlands.FrobeniusLabel
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tuning.Lathe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tape
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.PrimeDot

/-!
# Weight tape from a prepared diagram
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open PNT Real Restr Incidence Vertical

namespace Tuning

variable {K : GField}

structure Venue (s : Tuning) (v : FinPlace ℚ) (r : Request K K)
    (bad : Finset Nat.Primes) : Prop where
  L : log v.q = s.L
  over : LField.of (ClosureHom.id ℚ) ≤ K.toLField
  clear : ∀ p, p ∉ bad → (FinPlace.ratEquiv.symm p).Unram K
  bulk (p) : primes.L p ∈ s.zone → p ∈ r.primes ∧ p ∉ bad ∧ primes.L p ≤ 2 * s.size.R
  test : v.p ∈ r.primes ∧ v.p ∉ bad ∧ primes.L v.p ≤ 2 * s.size.R
  spare : r.anchor ∈ r.primes ∧ v.p ≠ r.anchor

variable {s : Tuning} {v : FinPlace ℚ} {r : Request K K} {bad : Finset Nat.Primes}

abbrev path (s : Tuning) (r : Request K K) (bad : Finset Nat.Primes) : Route r.V K.G :=
  route r bad s.size id

abbrev pin (w : r.V) := w.val.p

namespace Venue

variable (h : s.Venue v r bad)
include h

lemma votes : s.Bulk (s.path r bad) (pin (r := r)) r.primes where
  size := rfl
  cover _ e := (h.bulk _ e).1
  active _ e := (h.bulk _ e).2
  logP _ := rfl
  sum := r.dot_primes

lemma active {w : r.V} (e : pin w = v.p) : w ∈ (s.path r bad).active :=
  show pin w ∉ bad ∧ primes.L (pin w) ≤ _ by rw [e]; exact h.test.2

/-- Lift of Frobenius (cf. `Incidence.Packets.PacketEra`). -/
lemma lift {u : FinPlace ℚ} {w : r.V}
    (e : pin w = u.p) (a : pin w ∉ bad) :
    ∃ ψ, IsConj u.aFrob ψ ∧ K.proj ψ = (r.place w).arFrob ℚ := by
  have hu := h.clear _ (e ▸ a : u.p ∉ bad)
  obtain ⟨σ, he⟩ := (FinPlace.frobenius_label_iff (K := K) h.over u hu
      ((r.place w).arFrob ℚ)).mp ⟨r.place w, FinPlace.p_injective (by
        rw [FinPlace.p_restrict, Request.place, FinPlace.p_restrict]; exact e), by simp⟩
  rw [ClosureHom.id_galMap_apply] at he
  exact ⟨_, isConj_iff.mpr ⟨σ,rfl⟩, he⟩

lemma turns : ∃ f : r.V → Equiv.Perm K.G,
    (∀ w, pin w = v.p → f w = r.world.frob w) ∧
    ∀ w, ∃ ψ, IsConj v.aFrob ψ ∧ f w = Equiv.mulLeft (K.proj ψ) := by
  refine ⟨fun w => if pin w = v.p then r.world.frob w else Equiv.mulLeft (K.proj v.aFrob),
    fun _ e => ite_eq_left e, fun w => ?_⟩
  dsimp only
  split
  · rename_i e
    obtain ⟨ψ,c,d⟩ := h.lift e (h.active e).1
    exact ⟨ψ,c,by rw [d]; rfl⟩
  · exact ⟨_, IsConj.refl _, rfl⟩

omit h

def depths (s : Tuning) (r : Request K K) (p : Nat.Primes) (w : r.V) :=
  if pin w = p then s.size.d else 0

lemma dot {p} (hp : p ∈ r.primes) : r.world.dot (depths s r p) = s.size.d := by
  refine (r.dot_primes (fun q => if q = p then s.size.d else 0)).trans ?_
  simp [hp]

lemma nonneg (p) : 0 ≤ depths s r p :=
  fun _ => ite_nonneg (by exact (inv_pos.mpr (exp_pos _)).le) le_rfl

lemma focus {w : r.V} {p} (h : 0 < depths s r p w) : pin w = p := by
  contrapose! h
  exact (ite_eq_right h).le

variable {C : Ac.{0}} [Abel C] [Measured C] {D : Diagram C r.V r.A K.G}

include h

lemma lathe_exists (hv : D.Valid r.world)
    (hx : Works D r.world id (s.path r bad) (RegularSet K s.size.R)) :
    ∃ (d : Desk D r.world) (f : r.V → Equiv.Perm K.G),
      Nonempty (s.Lathe d (s.path r bad) (RegularSet K s.size.R) f) ∧
      ∀ w, ∃ ψ, IsConj v.aFrob ψ ∧ f w = Equiv.mulLeft (K.proj ψ) := by
  classical
  let d := depths s r v.p
  have e : r.world.dot d = s.size.d := dot h.test.1
  let x (i : r.A) := if i = none then s.size.H else 0
  have ex : width x = s.size.H := by simp [width,x]
  have ea : r.world.degree (-d) = s.size.d := by
    rw [← e]
    simp [World.degree, World.dot]
  let A : Desk D r.world := {
    x := x
    a := -d
    d := d
    valid := hv
    width := by rw [ex]; exact (exp_pos _).le
    degree := by rw [ea]; exact (inv_pos.mpr (exp_pos _)).le
    nonneg := nonneg _
    dot := e.trans ea.symm
    ordinary := fun hp => hx.routed.ordinary (h.active (focus hp))
  }
  let cut (i : s.Row) : Cut A := {
    e := depths s r r.anchor
    n := s.layers s.T i
    pos := s.layers_pos ..
    nonneg := nonneg _
    dot := (dot h.spare.1).trans ea.symm
    spare := fun hp => ite_eq_right fun g => h.spare.2 ((focus hp).symm.trans g)
  }
  obtain ⟨f,ff,ψ⟩ := h.turns
  refine ⟨A,f,⟨hx,rfl,ex,ea,show 1/16 ≤ (1/10:ℝ) by norm_num,?_,?_,cut,fun _ => rfl⟩,ψ⟩
  · intro w
    by_cases g : pin w = v.p
    · change (if pin w = v.p then s.size.d else 0) ≤ _
      rw [ite_eq_left g, Route.taps, ite_eq_left (h.active g)]
      have : 1 ≤ s.size.R := s.large
      exact s.tuned.fit.d_max.trans (exp_le_exp.mpr (show s.size.R ≤ 6 * s.size.R by linarith))
    · exact (ite_eq_right g).le.trans (hx.taps.nonneg w)
  · intro w hw
    have g := focus hw
    refine ⟨?_, ite_eq_left g, ff w g⟩
    change log (pin w).val = s.L
    rw [g, ← h.L, FinPlace.q_rat]

omit h

lemma reg [Fintype K.G] : RegularSet K s.size.R Finset.univ := by
  refine ⟨⊥, bot_le, ?_, fun _ _ _ => by simp⟩
  rw [GField.toLField_bot, LField.d_bot, Nat.cast_one]; exact s.large

private lemma turn_pow (g z : K.G) (n : ℕ) : (Equiv.mulLeft g ^ n) z = g^n * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', mul_assoc]; rfl

include h

theorem tape (hv : D.Valid r.world)
    (hx : Works D r.world id (s.path r bad) (RegularSet K s.size.R))
    {k : Type} [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]
    (R : Rows (AbsGal ℚ) k) (a : ℕ)
    (cov : ∀ x y, K.proj x = K.proj y → R.Congr a x y)
    (ok : Nat.Primes → Prop) (good : ∀ p, primes.L p ∈ s.zone → ok p)
    (req : Need) (hr : req.Ok C) :
    Tape R v ok s.n s.d s.ε s.δ s.T a req := by
  obtain ⟨d,f,⟨l⟩,hf⟩ := h.lathe_exists hv hx
  choose g eq using K.surjective_proj
  let : Fintype K.G := Fintype.ofFinite _
  refine ⟨C, inferInstance, inferInstance, d.X, s.Sites K.G, inferInstance, l.chart,
    g ∘ s.token, hr, l.len_eq, l.vertical ?_, ?_⟩
  · intro i w z
    obtain ⟨ψ,c,e⟩ := hf w
    let y := (s.U K.G (i,0)).label z
    refine ⟨g y, ψ, c, fun j => cov _ _ ?_⟩
    change K.proj (g ((f w ^ j.val) y)) = _
    rw [eq, e, turn_pow, map_mul, map_pow, eq]
  · rw [h.L]
    refine l.polls h.votes reg g ?_
    intro x y w hw e
    have ac := h.votes.active _ hw
    obtain ⟨ψ,c,gψ⟩ := h.lift (FinPlace.p_ratEquiv_symm _).symm ac.1
    refine ⟨good _ hw, ψ,c,cov _ _ ?_⟩
    rw [Function.comp_apply, eq, map_mul, gψ, eq]
    exact e.symm

end Venue
end Tuning

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
