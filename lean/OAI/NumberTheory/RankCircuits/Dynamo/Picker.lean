/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Surplus
public import OAI.NumberTheory.RankCircuits.Dynamo.CodeStart
public import OAI.NumberTheory.RankCircuits.Dynamo.Basin

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

theorem residue_min_on {I : NSA.Obj.{0}}
    (P : I → Prop) (lp : Legal P) (ne : ∃ x, P x)
    (f : I → 𝕜) (lf : Legal f) (cp : Code P) (cf : Code f) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  obtain ⟨x,h⟩ := ne
  let e y := if P y then -f y else -f x - 1
  have ce : Code e := by
    unfold e; code_via [cp,cf]
    intro i j a b; simp only [a,b]
  obtain ⟨z,m⟩ := max_code e (by unfold e; legal) ce ⟨x⟩
  have p : P z := by
    by_contra k
    have v := m x
    rw [show e x = -f x from ite_eq_left h, show e z = -f x - 1 from ite_eq_right k] at v
    cash
  exact ⟨z,p,fun y q => by simpa [e,q,p] using m y⟩

namespace Bay

theorem Basin.fee_bounds {a b : Bay} {i} (x : a.Basin i b) :
    0 ≤ a.fee i b ∧ a.fee i b ≤ rQ i := by
  rw [x.fee_eq]
  xrtrop [x.1.span_nn,x.2] unfold [rQ]

theorem fee_self (a i) : fee a i a = 0 := by simp [(basin_self a i).fee_eq,span]

theorem Basin.fee_add {a b c : Bay} {i j}
    (x : a.Basin i b) (y : b.Basin j c) (z : a.Basin i c) :
    a.fee i c = a.fee i b + b.fee j c := by

  have e : a.span c = a.span b + b.span c := by cash unfold [span]
  rw [z.fee_eq,x.fee_eq,y.fee_eq,e,Scale.res_add
    (by trop [x.1.span_nn,x.2])
    (by trop [y.1.span_nn,y.2])]

theorem code_basin (a i) : Code (Basin a i) := by
  unfold Basin; exact encodeTest _

theorem code_fee (a i) : Code (fee a i) := by
  unfold fee Scale.res'; exact encodeRes _ (fun _ => by trop)

/-- Extend step monotonicity to descendants in basin. -/
theorem from_steps {i j} (g : i+1 < j) {a}
    (f : Bay → 𝕜) (l : Legal f) (cf : Code f)
    (step : ∀ b, Basin a i b → ∀ c, Basin a i c → b.Step c → f c ≤ₐ[rQ j] f b)
    {c} (hc : Basin a i c) :
    f c ≤ₐ[rQ (i+1)] f a := by
  obtain ⟨b,x,m⟩ := residue_min_on (Basin a i) (by legal) ⟨c,hc⟩
    (fun b => (rQ j)⁻¹ * a.fee i b - f b) (by legal)
    (code_basin ..)
    (by code_via [code_fee a i,cf]; intro _ _ t u; rw [t,u])
  have eq : b = a := by
    by_contra ne
    obtain ⟨d,y,e⟩ := x.parent ne
    have diff : a.fee i b = a.fee i d + 1 := by
      have z : a.span b = a.span d + 1 := by cash [e.span_eq] unfold [span]
      rw [x.fee_eq,y.fee_eq,z,Scale.res_add (by trop [y.1.span_nn,y.2])
        topS.mod_one,Scale.res_one]
    xtrop [m d y,step d y b x e]

  subst b
  xtrop [m c hc,hc.fee_bounds,fee_self a i,rQ_gap g,rQ_gap (show i < i+1 by omega)]

end Bay

/-- Simultaneous plateau picker. Given potential vector with a small net
and entrywise step monotonicity, shrink basin to freeze potentials. -/
theorem pick {i j} (g : i+2 < j) {a : Bay}
    {I : NSA.Obj.{0}}
    (f : Bay → I → 𝕜) (l : Legal f) (cf : Code f)
    (bounds : ∀ b, a.Basin j b → ∀ x, 0 ≤ f b x ∧ f b x ≤ rQ i)
    (grid : HFinset I)
    (small : (HFinset.card grid : ℝˢ) ≼ₐ[chip (i+1)] 1)
    (net : ∀ x, ∃ y ∈ grid, ∀ b, a.Basin j b → f b x =ₐ[rQ i] f b y)
    (step : ∀ b, a.Basin j b → ∀ c, a.Basin j c → b.Step c → ∀ x, f c x ≤ₐ[rQ j] f b x) :
    ∃ b : Bay, (∀ c, b.Basin i c → a.Basin j c) ∧
      (∀ c, b.Basin i c → ∀ d, b.Basin i d → ∀ x, f c x =ₐ[rQ i] f d x) := by
  have cm : topS.Mod (HFinset.card grid) := by trop
  have cs : ρ (HFinset.card grid) ≼ₐ[rQ (i+1)] 1 := by
    xrtrop unfold [rQ]
  have : topS.Light grid := ⟨cm⟩
  let total b := Scale.sumOn grid (f b)


  obtain ⟨b,x,m⟩ := residue_min_on (a.Basin j) (by legal) ⟨_,a.basin_self j⟩
    (fun b => total b + (rQ (i+2))⁻¹ * a.fee j b)
    (by unfold total; legal)
    (Bay.code_basin ..)
    (by unfold total; code_via [Bay.code_fee a j,cf]; intro _ _ t u; rw [t,u])
  change Bay at b
  have gap1 := rQ_gap (show i < i+1 by omega)
  have gap2 := rQ_gap (show i+1 < i+2 by omega)
  have low : 0 ≤ total b := by
    unfold total; focus_sum; exact fun z => (bounds _ x z).1
  have up : total a ≤ ρ (HFinset.card grid) * rQ i := by
    rw [← Scale.sumOn_const grid (rQ i)]; unfold total; focus_sum
    exact fun z => (bounds _ (a.basin_self _) z).2
  have fb : a.fee j b ≺ rQ j := by
    xtrop [m a (a.basin_self j),a.fee_self j,rQ_gap g,x.fee_bounds]

  have sub (c) (y : b.Basin i c) : a.Basin j c := by
    rw [x.fee_eq] at fb
    have h : a.span b ≺ chip j := by
      xrtrop [x.1.span_nn,x.2] unfold [rQ]
    exact ⟨x.1.trans y.1, by xtrop [y.2,chip_gap (show i < j by omega)] unfold [Bay.span]⟩

  refine ⟨b,sub,?_⟩
  have stable (c) (y : b.Basin i c) (u) : f b u =ₐ[rQ i] f c u := by
    have z := sub c y

    have le (w) : f c w ≤ₐ[rQ (i+1)] f b w :=
      Bay.from_steps (show i+1 < j by omega) _ (by legal)
        (by code_via [cf]; intro _ _ e; rw [e])
        (fun d h e k s => step _ (sub _ h) _ (sub _ k) s w) y
    obtain ⟨w,mem,t⟩ := net u
    have sum : f b w - f c w ≤ₐ[rQ (i+1)] total b - total c := by
      classical
      rw [← Scale.sumOn_spike _ mem (f b w - f c w)]
      unfold total; focus_sum; intro v
      split
      · subst v; trop
      trop [le v]
    have h : total b ≤ₐ[rQ i] total c := by
      xtrop [x.fee_add y z,m c z,y.fee_bounds]
    xtrop [le w,t _ x,t _ z]
  exact fun c y d z u => by trop [stable c y u,stable d z u]

end OAI.NumberTheory.RankCircuits.Dynamo
