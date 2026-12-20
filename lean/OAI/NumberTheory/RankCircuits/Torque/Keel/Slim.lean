/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Keel.Ballast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


def taut (s : Slot) := Ready s ∧ s.self ≺ s.mu

variable {s : Slot}

structure Knife (s : Slot) where
  m : ℕˢ
  g : ℤˢ
  blade : Blade s m
  pos : 0 < g
  span : (m : ℝˢ) ≺ g
  fetch : (g : ℝˢ) ≤ m * hexp blade.w
  reach : (g : ℝˢ) ≺ shearBase * hsqrt s.a
  bill : (m : ℝˢ)/pencilWidth * blade.w ≺ s.a

lemma slim (h : taut s) : ∃ t : ℝˢ, 0 < t ∧ t ≺ 1 ∧
    s.t ≺ s.a * t * t * t ∧ squall⁻¹ ≤ t := by
  have m : s.t / s.a ≺ 1 := by xtrop only [h.2]
  refine ⟨hsqrt (hsqrt (s.t/s.a)) + squall⁻¹, ?_, ?_, ?_, ?_⟩ <;>
    xtrop only [m,Mid.blow]

lemma slim_log {t : ℝˢ} (p : 0 < t) (c : t ≺ 1) :
    hexp (hlog (2/t)) = 2/t ∧ 1 ≤ hlog (2/t) ∧ t*hlog (2/t) ≺ 1 := by
  have e : std (Real.exp 1) ≤ 2/t := by xtrop
  have b : hexp (hlog (2/t)) = 2/t ∧ 1 ≤ hlog (2/t) ∧ hlog (2/t) ≤ 2 * hsqrt (2/t) := by
    standardize with e p
    refine ⟨Real.exp_log (by positivity), (Real.le_log_iff_exp_le (by positivity)).mpr e, ?_⟩
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (2/t) by positivity)
    rw [Real.log_sqrt (by positivity)] at h
    linarith
  xtrop

lemma sharp (h : taut s) : Nonempty (Knife s) := by
  have j := h.1.1
  obtain ⟨t,p,c,a,b⟩ := slim h
  obtain ⟨m,d,u⟩ := Prism.two_near (x:=pencilWidth*s.a*t) (by xtrop)
  obtain ⟨g,_,v⟩ := Prism.two_near (x:=pencilWidth*s.a) (by xtrop)
  have l := slim_log p c
  have wide : 1 ≺ gust * t * t := by xtrop
  have bill : m / pencilWidth * hlog (2/t) ≺ s.a := by xtrop
  exact ⟨⟨m,g,
    ⟨h.1,d,(TwoSize.qn _).dvd d (by xtrop), by xtrop,
      hlog (2/t),t,l.2.1, by xtrop,c,p,by xtrop, by xtrop, by xtrop, by xtrop⟩,
    by exact_mod_cast (show 0 < (g : ℝˢ) by xtrop),
    by push_cast; xtrop,
    by push_cast; change _ ≤ _ * hexp (hlog (2/t)); xtrop +cash,
    by push_cast; xtrop, bill⟩⟩


private lemma launch (s : Slot) (x : ℝ)
    (g : ℤˢ) (p : 0 < g) (c : (g : ℝˢ) ≺ shearBase * hsqrt s.a) :
    ∃ d : ℤˢ, HasSt (phase s.a (d*g)) x := by
  have b : 0 < (g : ℝˢ) := by exact_mod_cast p
  let t := (g : ℝˢ) / shearBase / hsqrt s.a
  have n : 0 < t ∧ t ≺ 1 := by unfold t; xtrop
  have m : ∃ d : ℤˢ, |(d : ℝˢ)*t - std x| ≤ t := by
    generalize std x = y
    have nt := n.1
    generalize t = u at nt ⊢
    standardize with nt
    refine ⟨⌊y/u⌋,?_⟩
    rw [abs_le]
    have a := (le_div_iff₀ nt).mp (Int.floor_le (y/u))
    have b := (div_lt_iff₀ nt).mp (Int.lt_floor_add_one (y/u))
    constructor <;> linarith
  obtain ⟨d,m⟩ := m
  refine ⟨d,?_⟩
  have e : phase s.a (d*g) = d*t := by unfold phase t; push_cast; ring
  xtrop only [e,m,n]


@[trop_unfold] def faces {S : NSA.Obj.{0}} (s : Slot) (k : Shift S) (v : ℝ) :=
  ∀ i, HasSt (phase s.a (k i)) v

lemma head [PlaceAPI]
    {z : Archive} (F : Cab z) (h : taut s) (v w : ℝ) :
    ∃ m, ∃ f : Fan z s m, Cut F f ∧ f.rotor.bill ≺ s.a ∧ f.b = hpSub F.air.mix hpSnd ∧
      faces s f.left v ∧ faces s f.right w := by
  have r := h.1.good
  obtain ⟨k⟩ := sharp h
  have j : 0 < (k.g : ℝˢ) := by exact_mod_cast k.pos
  obtain ⟨d,a⟩ := launch s (v-w) k.g k.pos k.reach
  obtain ⟨l,t⟩ := launch s w 1 (by norm_num) (by push_cast; xtrop)
  rw [mul_one] at t
  let y := F.air.wing (std 5) (k.blade.dyad.dvd_cabin k.blade.vol)
  let f : Fan z s k.m :=
    ⟨k.blade,hpSub F.air.mix hpSnd,y,(F.air.orth_mix_wing ..).sub_left _,iconst _ k.g,
      by standardize; intro; intros; rfl,
      by standardize; intro; intros; rfl,
      fun _ => by rw [iconst_apply,abs_of_pos j]
                  exact ⟨by xtrop only [k.span,j],k.fetch⟩,l,d⟩
  have v' : faces s f.right w := by
    intro i
    rw [Fan.right,Arr.add_apply,Arr.smul_apply,iconst_apply,phase_add]
    change HasSt (phase s.a l + phase s.a (d * hpNode y i)) w

    have o : phase s.a (d * hpNode y i) ≺ 1 := by
      unfold phase at a ⊢
      push_cast at a ⊢
      xtrop only [a,k.span,j,hpNode_bdd y i]
    xtrop only [t,o]
  have u' : faces s f.left v := by
    intro i
    rw [Fan.left,show f.d = d from rfl, show f.h = iconst _ k.g from rfl]
    rw [Arr.add_apply,Arr.smul_apply,iconst_apply,phase_add]
    simpa using (v' i).add a
  have oy : hpOrth F.air.home y := F.air.orth_wing (by standardize; decide)
  have fr : hpFree F.air.home f.right := by
    apply hpFree.add
    · standardize; intro; intros; rfl
    · exact oy.node.smul _
  have fl : hpFree F.air.home f.left :=
    by
      rw [Fan.left,show f.h = iconst _ k.g from rfl]
      apply fr.add
      standardize; intro; intros; rfl
  exact ⟨_,f,⟨(F.air.orth_mix_wing ..).symm.sub_right _,⟨r,fun i => by xtrop only [u' i],fl⟩,
    ⟨r,fun i => by xtrop only [v' i],fr⟩⟩, by rw [f.bill]; exact k.bill,rfl,u',v'⟩
