module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Stride
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordAPI.BallChord
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact
import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Allowance

/-!
# Resonance versus a deep Bargain
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

variable (m : Booth S F A)

open Real

def crop (u : m.C.Strings → ℝ) (δ H : ℝ) (k : m.I → ℕ) : Set ℝ :=
  {y | ∃ x, m.Hits x k ∧ ∃ v ∈ m.prices u δ x, y = v - H*δ}

variable {m} {u : m.C.Strings → ℝ} {κ L M cap H δ : ℝ}

lemma harvested {q : ℝ} {k : m.I → ℕ}
    (hq : q ∈ lowerBounds (m.crop u δ H k)) {x} (hx : m.Hits x k) :
    H*δ + q ∈ lowerBounds (m.prices u δ x) :=
  fun _ h => le_sub_iff_add_le'.mp (hq ⟨x,hx,_,h,rfl⟩)

namespace Resonant

variable (echo : m.Resonant u κ L M cap) (hd : 0 < δ)
  (base : ∀ x, H*δ ∈ lowerBounds (m.prices u δ x))

def basket (echo : m.Resonant u κ L M cap) (hd : 0 < δ)
    (base : ∀ x, H*δ ∈ lowerBounds (m.prices u δ x)) :
    Basket m.I where
  crop := m.crop u δ H
  alive k :=
    ⟨_,0,fun i => ⟨0, by simpa using (m.threshold_pos (k i)).le⟩,_,
      ⟨m.portrait 0,.refl _ _,rfl⟩,rfl⟩
  low _ := by
    rintro _ ⟨x,_,_,h,rfl⟩
    exact sub_nonneg.mpr (base x h)
  step := by
    rintro i a b c row s hs t ht _ ⟨x,hx,v,hv,rfl⟩
    obtain ⟨y,p,q,fit,hp,hq,pq,out,inside⟩ := hx.step row
    have h := echo.star hd fit hp hq pq
      (fun z e => harvested hs (out z e)) (fun z e => harvested ht (inside z e)) v hv
    linarith only [h]

include echo hd base

lemma enter {x} (whole : m.Whole x) {r} (hr : 0 < r) (tick : m.Tick r) (fee : L*r ≤ cap)
    {v} (hv : v ∈ m.prices u (δ+M*r) x)
    {q} (hq : q ∈ lowerBounds (m.crop u δ H (fun _ => 2))) :
    H*δ*(2*m.P) + (H*δ+q)*r ≤ (v+2*(κ*(L*r)))*(2*m.P+r) := by
  have fit : m.Fits 0 x (2*r) r :=
    ⟨fun _ => by simp, whole,
      fun i => mul_le_of_le_one_left (exp_pos _).le (whole i)⟩
  refine echo.chord hd hr (by linarith [m.P_pos]) tick m.tick.double hr.le fee fit
    (fun _ _ => base _) (fun z hz => harvested hq (lands whole 2 (by simpa using hz)))
    v (by rwa [zero_add])

lemma finish (pos : 0 < cap) {N : ℕ} (hn : 2 ≤ N) (paid : N*m.P ≤ δ)
    {ε : ℝ}
    (high : ∀ n ∈ stencil R.p N m.I,
      H*δ + ε*δ ∈ lowerBounds (m.prices u δ (fun i => n i))) :
    ∀ y ∈ m.crop u δ H (fun _ => N), ε*δ*(N*m.P/2) ≤ y*(3*δ) := by
  have Np : (2:ℝ) ≤ N := by exact_mod_cast hn
  have P := m.P_pos
  obtain ⟨k,hk,hk'⟩ := choose_high P (δ := δ) (by nlinarith)
  rintro _ ⟨x,hx,v,hv,rfl⟩
  apply finishing hk' (by linarith) (base x hv)
  obtain ⟨n,hn,fit⟩ := hx.ends
  let a : m.Scripts := fun i => n i
  have ok : m.Fits a (x-a) (2*(N*m.P/2)) 0 := by
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact fit
  have inner (z) (hz : ‖z‖ = exp (-(k*m.P))) :
      H*δ+ε*δ ∈ lowerBounds (m.prices u δ (m.ray a (x-a) z)) := by
    rintro _ ⟨w,h,rfl⟩
    refine high n hn ⟨w,h.trans (m.close hd ok.base ?_),rfl⟩
    intro i
    rw [ray,add_sub_cancel_left,norm_mul,m.jingle_norm,hz]
    exact (mul_le_of_le_one_left (exp_pos _).le (ok.dir i)).trans (exp_le_exp.mpr (neg_le_neg hk))
  simpa only [mul_zero,add_zero] using
    echo.chord hd (by positivity) (hd.trans_le hk)
      (m.tick.scale N).half (m.tick.scale k) le_rfl (by rw [mul_zero]; exact pos.le)
      ok (fun _ _ => base _) inner v (by simpa using hv)

end Resonant

variable (hu : m.Admissible κ u) (api : Scene.BallChordAPI)
  {D y B ε : ℝ}

include hu api

lemma rebate (full : ∀ z ∈ m.showplace D, y*D ≤ u z)
    (d) (hd : d ∈ Set.Ioc 0 D) : ∀ z ∈ m.showplace d, y*d ≤ u z := by
  rintro z ⟨x,h⟩
  exact hu.chord api (m.c.face_target _ _ _ _ _ _ x)
    (fun z n => full z ⟨x,Scene.Near.symm n⟩) hd h.symm

lemma resonant_stencil [Fintype m.I] {N : ℕ}
    (echo : m.Resonant u κ L M cap)
    (b : 0 ≤ B) (ke : κ ≤ B) (ye : y ≤ B)
    (l : 0 ≤ L) (g : 0 ≤ M) (p : 0 < cap)
    (hn : 2 ≤ N)
    (big : 2^(Fintype.card m.I) * ((B*M+1+2*B*L)*3) < ε * N / 6)
    (d : N*m.P+1 ≤ D)
    (pay : ∀ n ∈ stencil R.p N m.I,
      ∀ z ∈ m.C.ball (m.face (fun i => n i)) D, (y+ε)*D ≤ u z) :
    ∀ d ∈ Set.Ioc 0 D, ∀ z ∈ m.showplace d, y*d ≤ u z := by
  have stock : 0 < N*m.P := mul_pos (by positivity) m.P_pos
  have d0 : 0 < D := by linarith
  apply rebate hu api
  by_contra miss
  obtain ⟨k,r,hk,t,hr,hrP,small,loss⟩ :=
    choose_small (L := L) (M := M) m.P_pos p
  let δ := D-M*r
  have paid : N*m.P ≤ δ := by unfold δ; linarith
  have depth : δ ∈ Set.Ioc 0 D :=
    ⟨stock.trans_le paid,sub_le_self _ (by positivity)⟩

  obtain ⟨H,hH,h,v,⟨x,w⟩,cheap⟩ :=
    cheap_point d0 hr
      (fun z g => hu.nonneg z (m.c.paradigm_of_showplace _ _ _ _ _ _ d0 g)) miss
  have base (x) : H*δ ∈ lowerBounds (m.prices u δ x) := by
    rintro _ ⟨v,n,rfl⟩
    exact rebate hu api h δ depth v (m.in_showplace x n)

  refine (echo.basket depth.1 base).clash (by positivity) hr hrP hn big paid ?_
    (echo.finish depth.1 base p hn paid ?_)
  · intro q hq
    apply entering (mul_nonneg (by norm_num) m.P_pos.le) hr.le (hH.trans ye) g rfl
      (mul_le_mul_of_nonneg_right ke (by positivity)) cheap
    have wx : m.Whole (m.offer ∘ x) := fun i => m.offer_norm _
    refine echo.enter depth.1 base wx hr (t.symm ▸ m.tick.split hk) small ?_ hq
    refine ⟨v,?_,rfl⟩
    rw [m.portrait_offer,show δ+M*r = D by unfold δ; ring]
    exact w
  · rintro n hn _ ⟨v,hv,rfl⟩
    rw [← add_mul]
    rw [m.portrait_int] at hv
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hH ε) depth.1.le).trans
      (hu.chord api (m.c.face_target _ _ _ _ _ _ _) (pay n hn) depth hv.symm)

end Booth

open Booth

lemma stage [MotionAPI] (api : Scene.BallChordAPI)
    (echo : ∀ (m : Booth S F A) {u κ L M cap}, 0 < cap →
      m.Relay u κ L M cap → m.Resonant u κ L M cap)
    (c : S.Center) (C : Scene S F) (t : Tag R.p F.K) (h : ∀ j, C.tag j = t)
    (s : c.Charts A) :
    c.Meridian C t h s := by
  rintro hp ⟨q,hq,rfl,ne⟩ pr B ε he
  obtain ⟨w,motion⟩ := MotionAPI.bounds S
  obtain ⟨L,l,on_⟩ := allows c C hp q hq ne h s pr
  let i := Fintype.ofFinite s.I
  let b := max B 0
  obtain ⟨N,hn,big⟩ := choose_capacity (Fintype.card s.I)
    (b*(w*L)+1+2*b*L) ε he
  have p : 0 < -Real.log ‖q‖ := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ne) hq)
  refine ⟨stencil R.p N s.I, stencil_finite .., N * -Real.log ‖q‖ + 1, by positivity, ?_⟩
  intro D d f g κ ke u hu y ye pay
  let m : Booth S F A := ⟨c,C,hp,q,hq,ne,h,s,pr,f,g⟩
  change m.Admissible κ u at hu
  let : Fintype m.I := i
  obtain ⟨cap,pos,t⟩ := Booth.relays (m := m) motion (on_ f g) l.le hu
  have b₀ : B ≤ b := le_max_left ..
  exact resonant_stencil hu api (echo m pos t) (le_max_right B _) (ke.trans b₀)
    (ye.trans b₀) l.le (mul_nonneg motion.pos.le l.le) pos hn big d pay

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
