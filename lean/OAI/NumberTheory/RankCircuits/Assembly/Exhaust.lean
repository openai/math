module

public import OAI.NumberTheory.RankCircuits.Assembly.Flats

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

/-- A contractive pseudodistance, shear invariant and satisfying the CAT quadrilateral. -/
structure Shadow (r : ℝ) (D : Param → Param → ℝ) : Prop where
  hr : 0 < r
  nonneg : ∀ p q, 0 ≤ D p q
  symm : ∀ p q, D p q = D q p
  tri : ∀ p q s, D p s ≤ D p q + D q s
  le : ∀ p q, D p q ^ 2 ≤ dsq r p q
  shift : ∀ p q k, D (p.shear k) (q.shear k) = D p q
  quad : ∀ p q s t, D p q^2 + D s t^2 ≤ D p s^2 + D p t^2 + D q s^2 + D q t^2

namespace Shadow

open scoped Matrix
local notation "Mat" => GL (Fin 2) ℝ

variable {r : ℝ} {D : Param → Param → ℝ}

private def Exact (_s : Shadow r D) (g : Mat) (v : Vec) : Prop :=
  ∀ u, D (flat g u) (flat g (u+v)) ^ 2 = dsq r (flat g u) (flat g (u+v))

variable (s : Shadow r D)

private theorem span {g : Mat} {v w : Vec}
    (hv : Exact s g (v+v)) (hw : Exact s g (w+w)) :
    Exact s g (v+w) := by
  intro u
  let p := flat g u
  let q := flat g (u+(v+v))
  let a := flat g (u+v-w)
  let b := flat g (u+(v+w))
  have e : dsq r p q + dsq r a b =
      dsq r p a + dsq r p b + dsq r q a + dsq r q b := by
    simp [p,q,a,b,dsq_flat,Fin.sum_univ_two]
    ring
  have h₁ : D p q ^ 2 = dsq r p q := hv u
  have h₂ : D a b ^ 2 = dsq r a b := by
    unfold b
    rw [show u + (v + w) = (u+v-w)+(w+w) by abel]
    exact hw _
  change D p b ^ 2 = _
  cash [s.le p a, s.le p b, s.le q a, s.le q b, s.quad p q a b]

private theorem finish
    (he : ∀ g, Generic g → ∀ v, Exact s g v)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  have h (p q : Param) (h : p.θ ≠ q.θ) : D p q ^ 2 = dsq r p q := by
    obtain ⟨g,hg,u,v,rfl,rfl⟩ := exists_flat_generic h
    simpa using he g hg (v-u) u
  by_cases hp : p.θ = q.θ
  swap; · exact h p q hp
  refine le_antisymm (s.le p q) ?_
  rw [← sq_ρ s.hr]
  suffices ρ r p q ≤ D p q by cash [ρ_nonneg r p q]
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨k,hk,hke⟩ : ∃ k ≠ 0, 2 * exp (q.v-q.h) * k^2 < e^2 := by
    have hc : Continuous (fun k => 2 * exp (q.v-q.h) * k^2) := by fun_prop
    have hu : ∀ᶠ k in 𝓝[≠] (0:ℝ), 2 * exp (q.v-q.h) * k^2 < e^2 :=
      hc.continuousWithinAt.eventually (gt_mem_nhds (by dsimp; cash))
    exact (eventually_mem_nhdsWithin.and hu).exists
  have hl : (ρ r p q)^2 ≤ D p (q.shear k)^2 := by
    rw [h _ _ (by simpa [shear,hp] using hk), sq_ρ s.hr, dsq_theta _ _ _ hp, dsq]
    exact add_le_add_left (SPD.coord_le_dsq_hv ..) _
  cash [s.nonneg p (q.shear k), s.tri p q (q.shear k), dsq_shear_le r q k, s.le q (q.shear k)]

include s

theorem exhaust_null
    (h : ∀ p q : Param, (∀ t, J r (p.chord q t) = J r p) → D p q ^ 2 = dsq r p q)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  refine s.finish ?_ p q
  intro g hg v
  have step (i : Fin 2) (u : Vec) (hu : u.1 i + u.2 = 0) : Exact s g u := by
    intro w
    obtain ⟨k,c,hk⟩ := chart_J s.hr hg i
    rw [← s.shift _ _ k,← dsq_shear _ _ _ k]
    apply h
    intro t
    rw [← shear_chord,chord_flat,
        ← exp_log (J_pos s.hr ((flat g w).shear k)),
        ← exp_log (J_pos s.hr ((flat g ((1-t) • w + t • (w+u))).shear k)),
        hk,hk]
    congr 1
    simp; cash
  let u : Vec := (![0,v.1 1 + v.2], 0)
  rw [show v = u + (v-u) by abel]
  apply s.span
  · exact step 0 _ (by simp [u])
  · exact step 1 _ (by
      change (v.1 1 - (v.1 1+v.2)) + (v.1 1 - (v.1 1+v.2)) + ((v.2-0)+(v.2-0)) = 0
      cash)

theorem exhaust_cone
    (cone : ∀ p q, J r p * exp (-√(b r) * D p q) ≤ J r q)
    (same : ∀ p q : Param, p.θ = q.θ → D p q ^ 2 = dsq r p q)
    (p q : Param) : D p q ^ 2 = dsq r p q := by
  refine s.finish ?_ p q
  intro g hg v
  have hr := s.hr
  have hb := b_pos hr
  have mono (p q) : log (J r p) - log (J r q) ≤ √(b r) * D p q := by
    have h := log_le_log (mul_pos (J_pos hr _) (exp_pos _)) (cone p q)
    rw [log_mul (J_pos hr p).ne' (exp_pos _).ne',log_exp] at h
    cash
  have dir (i j : Fin 2) (h : i ≠ j) (v : Vec)
      (hy : v.1 j = 0) (hz : v.2 = 2/r * v.1 i) : Exact s g v := by
    intro u
    refine le_antisymm (s.le _ _) ?_
    have e : dsq r (flat g u) (flat g (u+v)) = b r * v.1 i ^ 2 := by
      rw [dsq_flat,sum_two h]
      simp [hy,hz]
      cash unfold [b]
    rw [e]
    obtain ⟨k,c,hk⟩ := chart_J hr hg i
    have h₁ := mono ((flat g u).shear k) ((flat g (u+v)).shear k)
    have h₂ := mono ((flat g (u+v)).shear k) ((flat g u).shear k)
    rw [s.symm] at h₂
    simp only [hk,s.shift,Prod.fst_add,Prod.snd_add,Pi.add_apply,hz] at h₁ h₂
    have e : (b r * v.1 i)^2 ≤ (√(b r)*D (flat g u) (flat g (u+v)))^2 := by cash unfold [b]
    cash
  have axis (i j : Fin 2) (h : i ≠ j) (v : Vec) (hy : v.1 j = 0) : Exact s g v := by
    let z : Vec := (v.1, 2/r * v.1 i)
    rw [show v = z + (v-z) by abel]
    apply s.span
    · exact dir i j h _ (by simp [z,hy]) (by simp [z,mul_add])
    · intro u
      apply same
      simp [flat,ofRow,z]
  let z : Vec := (![v.1 0,0],0)
  rw [show v = z + (v-z) by abel]
  exact s.span (axis 0 1 (by decide) _ (by simp [z]))
    (axis 1 0 (by decide) _ (by change (v.1 0-v.1 0)+(v.1 0-v.1 0)=0; cash))
