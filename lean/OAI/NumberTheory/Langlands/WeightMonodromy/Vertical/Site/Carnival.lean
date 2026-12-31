module

public import OAI.NumberTheory.Langlands.Site
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Profile
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Masks
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale.Fit
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# The carnival

A site holds a festival with the single and multi lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Site

open Restr Incidence Season

variable {G L K V J A : Type} [Group G] [Group L] [Group K]
  [Finite L] [Fintype J] [Fintype A]
  {C : Ac} [Abel C] [Measured C]
  {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ} {P : Route J L}
  {d : Deck G L K} {s : V → ℝ}
  {D : Diagram C J A L} {W : World J A L}
  (z : Site b k c n P d s D W)
  {v : V} (hv : v ∈ b.tests) (r : Ticket P d (s v) (b.logQ v))

omit [Finite L] in
private theorem power (f : L) (j : ℕ) (l : L) :
    ((Equiv.mulLeft f : Equiv.Perm L) ^ j) l = f ^ j * l := by
  simp

include hv

private theorem profile (y g) : Profile (z.desk r) id (high d n (s v) y g) := by
  have hg : (high d n (s v) y g).Good := d.good (z.arena.span hv).pos
  refine ⟨hg, z.works.routed.toUniformLabels, (z.arena.high_quality hv _ _).fine.mono z.broad,
    fun {i} hi => ?_⟩
  obtain ⟨hl, φ, hφ, he, _⟩ := z.active r hi
  let : Finite K := Finite.of_surjective d.base d.onto
  apply hg.sheet (k := orderOf (d.base φ)) ((d.span ..).trans he)
  · intro l
    rw [hφ, power]
    exact d.return_mem ..
  · intro j hj hlt l hl
    rw [hφ, power]
    exact d.return_not_mem hj hlt hl

private def rack (y g) : Split z.X (high d n (s v) y g).Vert :=
  (z.profile hv r y g).survey.split.map Prod.snd

private theorem hosted (y g) :
    Hosted (len C) (z.charts.high (high d n (s v) y g))
      (z.rack hv r y g).layout (scale n).ε := by
  refine ⟨fun i => ?_, ?_⟩
  · simp [Split.layout]
    exact (z.profile hv r y g).le_vertex (z.le_taps r) z.width i
  · simp [z.arena.season.valid.ε_pos.le]

private def menu : Menu (z.desk r) n d (s v) z.charts where
  atSide y g := (z.profile hv r y g).survey
  hosted {y} _ g := z.hosted hv r y g

omit hv in
public theorem festival :
    Nonempty (Festival b k c n P d s (len C) z.charts) := by
  apply z.arena.exists_festival z.good z.incidence z.length
  intro v hv y g
  obtain ⟨r, _⟩ := z.arena.single hv _ (IsConj.refl _)
  exact ⟨_, z.hosted hv r y g⟩

private theorem slides (u : Cut (z.desk r)) (y a : ℝ) (g ψ : G) (σ : J → G)
    (he : ∀ i, d.key (σ i) = d.key ψ) (j : ℕ) (hj : 0 < j)
    (ha : a = j * b.logQ v) (hs : ∀ i, σ i = r.σ i ^ j)
    (ht : ∀ i, 0 < (z.desk r).d i → u.step * (z.desk r).d i ≤
      δ n * (high d n (s v) y g).highOrd P.H *
        (Real.exp (high d n (s v) (y+a) (ψ*g)).I.lo * W.L i)) :
    u.Slides ((z.menu hv r).atSide y g) ((z.menu hv r).atSide (y+a) (ψ*g))
      (fun i l => d.slide l (σ i) ψ (he i) a) (δ n) := by
  apply Profile.slides (z.profile hv r y g) u (z.profile hv r _ _) _
    (δ_pos _).le (δ_le _) (by simp [high])
  · intro i hi
    obtain ⟨hl, φ, hφ, _, j', hj', he', hr⟩ := z.active r hi
    refine ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans hl, j'*j, Nat.mul_pos hj' hj, fun l => ⟨?_, fun h => ?_⟩⟩
    · rw [← show a = ↑(j'*j) * W.L i by rw [ha, he', Nat.cast_mul]; ring]
      exact d.seg_slide ..
    · rw [id_eq, id_eq, d.lab_slide]
      rw [hs, map_pow, hr, ← pow_mul, hφ, power, mul_right_inj]
  · rw [show Restr.width (z.desk r).x = P.H from z.width]
    exact ht

omit hv

variable (F : Festival b k c n P d s (len C) z.charts)

public theorem single : F.scene.Single := by
  intro v hv ψ hψ
  obtain ⟨r, hr⟩ := z.arena.single hv ψ hψ
  obtain ⟨m, hm, ht⟩ := z.thin_any hv r
  refine ⟨_, Menu.match_of_slides F hv (z.menu hv r) (z.cut r m hm) ψ ?_⟩
  intro j hj y _ hy g
  exact z.slides hv r _ _ _ _ _ (fun _ => ψ^j) (fun _ => rfl) j hj rfl
    (fun i => congrArg (·^j) (hr i).symm)
    (fun _ => ht _ _ hy _ _)

public theorem multi : F.scene.Multi := by
  intro v hv ψ hψ
  obtain ⟨r, hc, he, hp, hm⟩ := z.arena.multi hv ψ hψ
  apply Menu.strips_of_slides F hv (z.menu hv r) (z.cut r _ (layers_pos n))
    ψ r.σ hc hp he z.arena.fine
  · intro g
    exact z.slides hv r _ _ _ _ _ _ he 1 Nat.one_pos (by simp) (by simp)
      (fun _ => z.thin_many hv r hm _ _)
  · intro g
    have fit := z.arena.high_fit hv z.arena.season.window_far g
    refine ⟨_, (z.profile hv r _ _).anchor z.good.toValid z.works.upper z.width z.degree
      fit (z.arena.high_quality hv _ _), ?_⟩
    let : Finite K := Finite.of_surjective d.base d.onto
    rw [z.arena.eq_scale, d.hi]
    have h := z.arena.season.order_band d z.arena.small (z.arena.span hv) (10*early n) g
    exact z.arena.season.anchor_fee ((pow_nonneg (E_pos _).le _).trans h.1) h.2

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Site
