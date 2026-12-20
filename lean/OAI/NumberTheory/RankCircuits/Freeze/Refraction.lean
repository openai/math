module

public import OAI.NumberTheory.RankCircuits.Freeze.Geode
public import OAI.NumberTheory.RankCircuits.SPD.HChamber
public import OAI.NumberTheory.RankCircuits.Flags.UI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St


variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Nearly isometric. -/
def HMirror (Y : HPanel n → V.Pt) :=
  ∀ ⦃p q⦄, NS p → NS q → (Y p).d (Y q) =ₐ[2] g.res (hdist p q)

/-- Calibrated on the isometric embedding. -/
structure HCalibrated (Y : HPanel n → V.Pt) (x : Hy (n → ℝ)) (J : Loss V) : Prop where
  matches_price : ∀ ⦃p : HPanel n⦄, NS p → J (Y p) =ₐ[2] g.res (p.price x)
  supports : ∀ ⦃p : HPanel n⦄, NS p → ∀ ⦃t : ℝˢ⦄, 0 < t → t ≼ 1 → 1 ≼ t →
    SupportLine (Y p) (Y (p.flow x t)) (g.res (p.price x)) (g.res t) J

variable {Y : HPanel n → V.Pt} {x : n → ℝ} {J : Loss V}

namespace Mine

theorem nearby {x : ℝˢ} {a : ℝ} (h : Near x a) (g : Scale) :
    HasSt (g.res x) a := by
  change _ =ₐ[2] g.ofReal a
  rtrop [h.almost]

theorem nearby_pos {x : ℝˢ} {a : ℝ} (h : Near x a) (p : 0 < x) (n : 1 ≼ x) : 0 < a := by
  have : 0 < std a := by trop [h.almost]
  by_contra! t
  exact this.not_ge (by standardize; assumption)

end Mine

namespace HMirror

theorem bounded (h : HMirror Y) {p q} (hp : NS p) (hq : NS q) :
    (Y p).d (Y q) ≼ 1 := by rtrop [hp.hdist hq,h hp hq]

theorem dsq (h : HMirror Y) {p q : HPanel n} (hp : NS p) (hq : NS q) :
    (Y p).d (Y q) ^ 2 =ₐ[2] g.res (p.dsq q) := by
  rw [← HPanel.hdist_sq,Scale.res_pow (by trop [hp.hdist hq])]
  exact (h hp hq).pow (h.bounded hp hq) _

theorem mirror (h : HMirror Y) : Mirror fun p => Y (std p) := by
  intro p q
  have := h.dsq (ns_std p) (ns_std q)
  rw [HPanel.dsq_std,Scale.res_std] at this
  exact this

theorem near (h : HMirror Y) {p a} (hp : Near p a) :
    (Y p).d (Y (std a)) ≺ 1 := by rtrop [hp.hdist,h hp.ns (ns_std a)]

theorem ui (h : HMirror Y) (u : ∀ a b, (Y (std a)).UI (Y (std b)))
    {p q} (hp : NS p) (hq : NS q) : (Y p).UI (Y q) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact (Pt.UI.of_tiny (h.near ha)).trans ((u a b).trans (Pt.UI.of_tiny (h.near hb)).symm)

/-- Isometry from standard parameters plus continuity. -/
theorem mk (h : Mirror fun p => Y (std p))
    (c : ∀ ⦃p a⦄, Near p a → (Y p).d (Y (std a)) ≺ 1) : HMirror Y := by
  rintro p q ⟨a,ha⟩ ⟨b,hb⟩
  let hp := c ha; let hq := c hb
  have m' := h a b
  rw [← Panel.dist_sq] at m'
  have m : (Y (std a)).d (Y (std b)) =ₐ[2] g.res (hdist p q) := by
    have k := Mine.nearby (ha.dist hb) g
    have i := (m'.eq (k.pow 2)).mp rfl
    have n : 0 ≤ g.res (hdist p q) := by rtrop [ha.ns.hdist hb.ns]
    suffices ∀ x y : g.R, 0 ≤ x → 0 ≤ y → x^2 =ₐ[2] y^2 → x =ₐ[2] y from
      this _ _ (Pt.d_nonneg ..) n i
    intro x y hx hy h
    have : (x-y)^2 ≤ |x^2-y^2| := by cash only [hx,hy]
    trop only [h,this]
  refine AlmostEq.trans ?_ m
  trop only [hp,hq,(Y p).abs_d_sub (Y (std a)) (Y q),
    (Y q).abs_d_sub (Y (std b)) (Y (std a)),
    (Y q).d_comm (Y (std a)), (Y (std a)).d_comm (Y (std b))]

end HMirror

theorem HCalibrated.std_calibrated (h : HCalibrated Y (std x) J) :
    Calibrated (fun p => Y (std p)) x J where
  matches_price p := by
    have := h.matches_price (ns_std p)
    rw [HPanel.price_std,Scale.res_std] at this
    exact this
  supports p t ht := by
    have a : 0 < std t := by standardize; assumption
    have := h.supports (ns_std p) a (by trop) (by trop)
    rwa [HPanel.flow_std,HPanel.price_std,Scale.res_std,Scale.res_std] at this

theorem Calibrated.supports_near (c : Calibrated (fun p => Y (std p)) x J)
    (m : HMirror Y)
    {p : HPanel n} (hp : NS p) {t : ℝˢ} (ht : 0 < t) (hu : t ≼ 1) (hl : 1 ≼ t) :
    SupportLine (Y p) (Y (p.flow (std x) t))
      (g.res (p.price (std x))) (g.res t) J := by
  intro F f
  obtain ⟨a,hp⟩ := hp
  obtain ⟨s,hs⟩ := ns_real.mpr hu
  have ps := Mine.nearby_pos hs ht hl
  have hn := hp.pan_flow x hs
  have i := has_sts f
  have j := has_sts (show (Y (p.flow (std x) t)).d F ≼ 1 by
    trop [m.bounded hn.ns hp.ns,(Y (p.flow (std x) t)).d_triangle (Y p) F])
  have ne {X X' : V.Pt} {r : ℝ} (e : X.d X' ≺ 1) (k : HasSt (X.d F) r) :
      HasSt (X'.d F) r :=
    AlmostEq.trans (by trop only [e,X.abs_d_sub X' F]) k
  have i' := ne (m.near hp) i
  have j' := ne (m.near hn) j
  have den : 2*s ≠ 0 := by positivity
  refine AlmostLE.trans ?_ (c.supports a ps F (by trop [(Y p).abs_d_sub (Y (std a)) F, m.near hp]))
  have rhs := (HasSt.ofReal g (a.price x)).mul ((HasSt.one).add
    ((((i'.pow 2).add ((HasSt.ofNat 3).mul ((HasSt.ofReal g s).pow 2))).sub (j'.pow 2)).div
      ((HasSt.ofNat 2).mul (HasSt.ofReal g s)) den))
  have ts := Mine.nearby hs g
  have lhs := (Mine.nearby (hp.pan_price (near_std x)) g).mul (HasSt.one.add
    ((((i.pow 2).add ((HasSt.ofNat 3).mul (ts.pow 2))).sub (j.pow 2)).div
      ((HasSt.ofNat 2).mul ts) den))
  exact (lhs.le rhs).mp le_rfl

theorem Calibrated.extend (c : Calibrated (fun p => Y (std p)) x J)
    (m : HMirror Y) (hx : x ≠ 0)
    (u : ∀ ⦃p : HPanel n⦄, NS p → J (Y p) ≤ₐ[2] g.res (p.price (std x))) :
    HCalibrated Y (std x) J where
  supports {_} hp {_} := c.supports_near m hp
  matches_price {p} hp := by
    refine (u hp).antisymm (AlmostLE.trans ?_ (c.supports_near m hp zero_lt_one
      (by trop) (by trop) (Y p) (by simp; trop)))
    rw [Pt.d_self,Scale.res_one]
    have k : (Y (p.flow (std x) 1)).d (Y p) ^ 2 =ₐ[2] 3 := by
      apply AlmostEq.trans (m.dsq (hp.pan_flow _ (ns_real.mpr (by trop))) hp)
      have h := p.dsq_flow (show std x ≠ 0 by standardize; assumption) 1 0
      norm_num at h
      rw [h,Scale.res_ofNat]; exact .refl _
    have b : (1 : g.R) =ₐ[2] 1 + (0^2 + 3*1^2 - (Y (p.flow (std x) 1)).d (Y p)^2)/(2*1) :=
      by trop +ring only [k]
    simpa only [mul_one] using (b.mul_left (show g.res (p.price (std x)) ≼ 1 by
      rtrop [(hp.pan_price (ns_std x)).bounded])).le

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
