module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Haze
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Size
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chart

/-!
# With clear tags: carrying Haze through prefix diagonals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Tori _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}
variable (a : l.Rig) {z : S.Timbre p} {s : ℝ}

lemma hop_gauge (z : S.Timbre p) (i : Bool) (j : l.J) :
    a.hopF (a.tags z) i (l.field.gauge j) = l.field.gauge j := by
  cases i
  · rfl
  · exact l.field.gauge_fixed j

lemma Clear.mono (h : Clear s z) {t} (le : t ≤ s) : Clear t z := TagSynch.mono h le

private abbrev res (S : FieldSetup F) (p : Nat.Primes) : S.Timbre p :=
  fun _ => Tag.residual ..

private lemma z_res (j) : (a.tags (res S p)).z j = pu := by
  apply Units.ext
  rw [Tags.z_val,pu_val]
  exact map_natCast (algebraMap (WI p) (WR p)) _

lemma Clear.pr (h : Clear s z) (i v) :
    Congr (dep p s) (a.pr (a.tags z).z i v) (dg (powv pu (a.weight i v))) := by
  rw [← a.pr_const _ (fun _ _ => z_res a _)]
  exact (tagged_of_synch h (t := fun _ => s) (fun _ => le_rfl)).pr i v

local notation "λp" => Laurent.pu p (unitBall (K₀ p))

private lemma frame_p : Units.map Frame.of.toMonoidHom λp = pu := by
  apply Units.ext
  rw [pu_val]
  exact map_natCast Frame.of _

private lemma fil (c : Cochar S.n S.Emb) (hc : ∀ e i, -(S.spanCost : ℤ) ≤ c e i) :
    (Gauge.matrix (dg (powv λp c))).Fil (-S.spanCost) := by
  classical
  intro e i j
  rw [Gauge.matrix_apply,dg_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    exact (Laurent.pz_fil (c e i)).weaken (hc e i)
  · rw [Matrix.diagonal_apply_ne _ h]
    exact Laurent.zero_fil _

lemma Haze.pr {b} {x y : S.MG (WR p)} (g : Haze s b x y) (h : Clear s z) (i v) :
    Haze s (b - 2*S.spanCost) (x * a.pr (a.tags z).z i v) (y * a.pr (a.tags z).z i v) := by
  have hw (e j) := (a.abs_weight i v e j).trans (Int.ofNat_le.mpr S.legs_span)
  have hb : (dg (powv λp (a.weight i v))).Bounded S.spanCost := by
    refine ⟨fil _ (fun e j => (abs_le.mp (hw e j)).1), ?_⟩
    rw [← map_inv, ← powv_neg]
    exact fil _ (fun e j => neg_le_neg (abs_le.mp (hw e j)).2)
  refine g.right hb ?_
  rw [map_dg,vmap_powv,frame_p]
  exact h.pr a _ _

lemma Clear.diag (h : Clear s z) (j) :
    Congr (dep p s)
      ((a.profile.step j).diag ((a.tags z).z j))
      (Gauge.map Frame.of ((a.profile.step j).diag λp)) := by
  rw [Gauge.Congr,Step.map_diag,Step.map_diag,Step.map_diag]
  rw [frame_p, ← z_res a j]
  exact congrArg _ ((tagged_of_synch h (t := fun _ => s) (fun _ => le_rfl)).z j rfl)

variable {a} {d d' : a.Dress (WI p)} {t : a.Zone → ℝ} {i : Bool}
    {B B' : Bool → S.MG (WR p)} {x y : a.String z}
    {j : l.J}

local notation "π" => algebraMap (WI p) (WR p)

abbrev Dress.start (d : a.Dress (WI p)) (z : S.Timbre p)
    (B : Bool → S.MG (WR p)) (i : Bool) :=
  a.enter (a.tags z) B i * Gauge.map π (d.P i)

private lemma post {b} (hs : Clear s z)
    (h : Haze s b (d.start z B i) (l.field.gauge j * d'.start z B' i)) (v) :
    Haze s (b-2*S.spanCost) (d.line (a.tags z) B i v)
      (l.field.gauge j * d'.line (a.tags z) B' i v) := by
  simpa only [Dress.line,Dress.start,mul_assoc] using h.pr a hs i v

private lemma second (rt : Rhythm p.val t)
    (hs : Clear (t (.inl i)) z)
    (bx : d.Solves (a.tags z) B) (by' : d'.Solves (a.tags z) B')
    (base : Haze (t (.inl i)) S.digits (d.start z B i) (l.field.gauge j * d'.start z B' i))
    (q : d.Q i = 1) (q' : d'.Q i = 1)
    (next : Congr (dust p (t (.inl (!i))) S.digits) (d.P (!i)) (d'.P (!i))) :
    Haze (t (.inl (!i))) (S.digits-2*(S.spanCost:ℤ))
      (d.start z B (!i)) (l.field.gauge j * d'.start z B' (!i)) := by
  have mid : Haze (t (.inl (!(!i)))) (S.digits-2*(S.spanCost:ℤ))
      (B i) (l.field.gauge j * B' i) := by
    rw [Bool.not_not,bx.eqn i,by'.eqn i,q,q',map_one,mul_one,mul_one]
    exact post hs base _
  have h := mid.hop z rt (!i)
  rw [map_mul,hop_gauge] at h
  rw [Dress.start,Dress.start,enter,enter,Bool.not_not,← mul_assoc]
  exact h.mul_integral next (by have := S.digits_bound; omega) (by omega)

lemma handoff (rt : Rhythm p.val t) (hs : ∀ k, Clear (t k) z)
    (bx : d.Plays (a.tags z) B x) (by' : d'.Plays (a.tags z) B' y)
    (base : Haze (t (.inl i)) S.digits (d.start z B i) (l.field.gauge j * d'.start z B' i))
    (q : d.Q i = 1) (q' : d'.Q i = 1)
    (next : Congr (dust p (t (.inl (!i))) S.digits) (d.P (!i)) (d'.P (!i)))
    (aux : ∀ k, Congr (dust p (t (.inr k)) S.digits) (d.aux k) (d'.aux k)) :
    LinkBox (a.times t) x ((a.cue z).shift j y) := by
  have := S.digits_bound
  have := S.span_ge
  constructor
  · intro v
    change Coset.Close (dep p (t (.inl (a.atBlock v)))) _ (l.field.gauge j • y.lat v)
    rw [bx.lat (a.on_at v), by'.lat (a.on_at v), Coset.smul_mk]
    rcases show a.atBlock v = i ∨ a.atBlock v = !i by cases i <;> cases a.atBlock v <;> simp
      with h | h <;> rw [h]
    · exact (post (hs _) base v).close (by omega)
    · have g := second rt (hs _) bx.toSolves by'.toSolves base q q' next
      exact (post (hs _) g v).close (by omega)
  · intro k
    change Coset.Close (dep p (t (.inr k))) _ (y.aux k)
    rw [bx.aux,by'.aux]
    exact ((Haze.integral (aux k) (by omega)).right (Step.bounded_diag_p _)
      ((hs _).diag a _)).close (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
