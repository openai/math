module

public import OAI.NumberTheory.Langlands.Search.Backdrop
import OAI.NumberTheory.Langlands.Search.Setup.Degrees
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Cut-scale return contract

Package fixed search output to drive packet construction.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Search

open Filter Topology

public structure Catch {I : Type} (U : UFrame I)
    {L : Type} {S : I → Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    (D : Degree L) (Λ : I → ℝ) (d : ∀ i, Degree (S i)) (H : ∀ i, Score L → Score (S i))
    (Prize : Score L → Prop)
    (k : ∀ i, S i) (c : I → ℝ) : Prop where
  finite (i) : d i (k i) ≠ ⊥
  pos (i) : 0 < c i
  mass : Tendsto (fun i => c i * rk (k i)) U.f (𝓝 (den L))
  cheap : Tendsto (fun i => ↑(c i) * d i (k i)) U.f (𝓝 0)
  recover {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {E : Degree M}
    (R : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c M) :
    E.Neutral → R.Relaxes (fun i u => d i u.val) E →
      ∃ C : Compress D E, Backdrop D E Λ d H R C.S ∧ ∀ f, Prize f → C.Rec f

lemma mass_eq {I : Type} {U : UFrame I} {c : I → ℝ}
    {S : I → Type} {M : Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice M] [Ranked M] {k : ∀ i, S i}
    (R : RankLimit U (fun i => RankIcc (bot_le (a := k i))) c M)
    {m : ℝ} (h : Tendsto (fun i => c i * rk (k i)) U.f (𝓝 m)) :
    den M = m := by
  apply tendsto_nhds_unique _ h
  simpa [den,RankIcc.rk_eq] using R.tendsto_rk ⊤

variable {I : Type} {d : Setup I} {L : Type} {S : d.Ω → Type}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [∀ w, CompleteLattice (S w)] [∀ w, Ranked (S w)] [∀ w, CutOK (S w)]
    {H : ∀ w, Score L → Score (S w)}
    {x : ∀ w : d.Ω, Tray d.g (d.n w.2) L}
    {D : Degree L} {e : ∀ w, Degree (S w)}
    {h : ∀ w, S w → EReal}
    {Prize : Score L → Prop}

lemma reaches (O : SearchOutput (L := fun _ => L) d H h x)
    {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {c : d.Ω → ℝ}
    (R : RankLimit d.W (Harbor (L := fun _ => L) d H x) c M)
    (dm : den M = den L) (hp : 0 < den L) {f} (hf : Score.Bounded f) :
    R.Reaches (fun w => (H w f).slice bot_le) (receive R f) := by
  obtain ⟨a,b,hr⟩ := hf
  have bd := ((O.fixed R dm hp).1 hr).bounded
  have t := O.arrival R (dm.symm ▸ hp)
  exact RankLimit.reaches_of_high bd (O.l2.mono fun _ h => h _ hr.bounded.l2)
    (t.receives (sBounded_const.mpr hr.bounded)) fun z => by
      have hx : f.InRange a (max b z) := ⟨hr.1, hr.2.trans (Score.constant_mono (le_max_left ..))⟩
      obtain ⟨h1,h2,h3⟩ := t.cap (.of_forall fun _ => hx)
      exact ⟨_,le_max_right b z,bd.l2,h1,h2,h3⟩

public lemma SearchOutput.cast_net
    (O : SearchOutput (L := fun _ => L) d H h x)
    (he : ∀ w u, h w u = -e w u)
    (fin : ∀ w, h w (searchCut (L := fun _ => L) d H x w) < ⊤)
    (award : ∀ f, Prize f → Award d H h x f)
    (hb : ∀ w, BasicCompartment (d.cfg w).Λ D (e w) (H w)) :
    ∃ k c, Catch d.W D (fun w => (d.cfg w).Λ) e H Prize k c := by
  obtain ⟨j⟩ := d.W.nonempty
  have hp := (hb j).den_pos
  let k := searchCut (L := fun _ => L) d H x
  let c w := if 0 < rk (k w) then den L / rk (k w) else 1
  have mass : Tendsto (fun w => c w * rk (k w)) d.W.f (𝓝 (den L)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [O.pos] with w hw
    rw [show c w = _ from ite_eq_left hw, div_mul_cancel₀ _ hw.ne']
  refine ⟨k,c,fun w => ?_, fun w => ?_,mass,?_,?_⟩
  · have f := fin w
    rw [he] at f
    exact fun h => f.ne (by rw [show searchCut (L := fun _ => L) d H x w = k w from rfl,h];simp)
  · unfold c
    split <;> positivity
  · have g := EReal.tendsto_coe.mpr (tendsto_const_nhds (x := -den L) |>.div_atTop
      (d.degΛ.large (by positivity)))
    have t := EReal.Tendsto.mul g O.cost (by simp) (by simp) (by simp) (by simp)
    rw [mul_zero] at t
    refine t.congr' ?_
    filter_upwards [O.pos] with w hw
    have hp := (hb w).pos
    rw [he,mul_comm (-_), ← mul_assoc, ← EReal.coe_mul, show c w = _ from ite_eq_left hw,
      show -den L / (d.cfg w).Λ * ((d.cfg w).Λ / rk (k w)) = -(den L / rk (k w)) by field_simp,
      EReal.coe_neg,neg_mul_neg]
  intro M _ _ _ E R hE hr
  have dm := mass_eq R mass
  have db : Backdrop D E _ e H R (receive R) :=
    ⟨hE,hb,hr, reaches O R dm hp⟩
  obtain ⟨C,eC,r⟩ := (O.fixed R dm hp).2 db.slack
  exact ⟨C,eC.symm ▸ db,fun f hf => r _ (award _ hf)⟩

end OAI.NumberTheory.Langlands.Search
