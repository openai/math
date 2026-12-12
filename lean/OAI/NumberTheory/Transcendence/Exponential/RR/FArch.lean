module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FFitted
public import OAI.NumberTheory.Transcendence.Exponential.RR.FGrowth
public import OAI.NumberTheory.Transcendence.Exponential.RR.FShrinking
import OAI.NumberTheory.Transcendence.Exponential.RR.SArithmetic

/-!
# Running the engine

`Arch` gives the conclusion on a cover of an open line. In addition,
the instruction has a two-point family property, formulated with
the disk-side hypotheses we have yet to verify.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker
open Filter

variable {k α : Type} [Field k] [NumberField k] [Algebra k qbar]
  {l : Line k} {A : Cover l} {T : Tower A} {a b : Point k A}
  [Fintype α] {D I : Type}
  [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
  {M : α → Matrix I I k}
  {B ε P h : ℝ} {r c L : ℕ}

/-- Family property, for a particular sheet enumeration at b. -/
def Family (ω : α → Ω[A⁄k]) (gb : Tests b)
    (ia : D ≃ Sheet T.Y a) (ib : D ≃ Sheet T.Y b)
    (w : K.Packet T.Z (A.z a) (A.z b) B)
    (t : Stops M r) (P ε : ℝ) (c : ℕ)
    (H : Gate (D × I) L qbar) : Prop :=
  ∀ (Q : ℝ), L ≤ Q →
    ∀ {ι : Type} [Fintype ι] (d : ℕ) (m : Model (D × I) ι),
      m.Light (split T.Y {a,b}) P d →
      ∃ H' : Gate (D × I) L (MvPolynomial ι qbar),
        PolySize (split T.Y {a,b}) (2*d) (Q * R D r ^ c) H' ∧
        (∀ {p : ℕ} [Fact p.Prime] (σ : qbar →+* ℂ_[p]) x G, m.Represents σ x G →
          S.Shift P ε (σ (algebraMap k qbar (A.z a - A.z b)))
            ((port ω t ia w).map σ) ((port ω t ib w).map σ) G →
            MatSmall (-Q) (H'.map (MvPolynomial.eval₂Hom σ x) - H.map σ)) ∧
        ∀ (σ : k →+* ℂ) (v : Sol σ qbar) (x : ι → ℂ),
          (∀ i, ‖x i‖ ≤ exp (√P)) →
          ∀ G, m.Represents v.toRingHom x G →
          ∀ {W J : Type} [Fintype W] [Fintype J] [DecidableEq W] [DecidableEq J]
              (C : Coord (W × D × J) (D × I) ℂ), C.Small P →
            ∀ τ, 0 ≤ τ → Passes ω M ib gb v (C.comp G).mat (C.comp G).inv τ →
              Sensitive P (R D r) c Q (H'.map (MvPolynomial.eval₂Hom v.toRingHom x)) C τ

/-- Archimedean construction, with two-point family. -/
def ArchOpt (o : Option KitPair) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] [Algebra k qbar]
    (l : Line k) (A : Cover l) (_ : GeoConn k A) (a b : Point k A)
    (α : Type) [Fintype α] (ω : α → Ω[A⁄k])
    (σ : k →+* ℂ) (γ₀ : Loops a σ)
    (ga : Tests a) (gb : Tests b)
    (ε H₀ : ℝ) (_ : 0 < ε),
  ∃ (c : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ P : ℝ in atTop,
  ∀ (T : Tower A) (_ : GaloisCover T.Y a)
    (D I : Type) [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I] [Nonempty I]
    (M : α → Matrix I I k) (r : ℕ) (t : Allowed D M r (P^δ))
    (ia : D ≃ Sheet T.Y a)
    (v : Sol σ qbar)
    (L : ℕ) (_ : P ≤ L),
  Select o (recipeGate ω t.stops ia v γ₀ L) fun H =>
    Conclusion ω ga γ₀ v M ia P r c H ∧
    FieldBounds (split T.Y {a,b}) (R D r ^ c) ∧
    ∃ (B h : ℝ) (w : K.Packet T.Z (A.z a) (A.z b) B),
      Regime k α B h P ∧ P^δ ≤ h ∧ H₀ ≤ h ∧
      ∀ ib, Family ω gb ia ib w t.stops P ε c H

/-- Basic version, just asking for existence. -/
def Arch : Prop := ArchOpt none

/-- With a fixed recipe. -/
def ArchSmart : Prop := ∃ s, ArchOpt (some s)

theorem OnCover.assemblyStep (arch : Arch) : OnCover := by
  classical
  intro k _ _ _ l A geo a α _ ω σ γ g
  obtain ⟨c,δ,hδ,h⟩ := arch k l A geo a a α ω σ γ g g 1 0 one_pos
  refine ⟨c,δ,hδ,?_⟩
  filter_upwards [h] with P hp Y gal D I _ _ _ _ M r t i v L hL
  obtain ⟨H,u,-⟩ := hp (Tower.of Y) gal D I M r t i v L hL
  exact ⟨H,u⟩

namespace Allowed

omit [DecidableEq D] [Fintype D] [Fintype α] [Algebra k qbar] in
lemma mono (t : Allowed D M r h) {h'} (le : h ≤ h') : Allowed D M r h' :=
  ⟨t.dim.trans le, t.depth.trans le, t.size.trans le, t.stops⟩

variable [Nonempty D] [Nonempty I]

omit [DecidableEq D] [Fintype α] [Algebra k qbar] in
lemma R_le (t : Allowed D M r h) (hh : 2 ≤ h) : R D r ≤ 3*h := by
  have d := t.dim
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul] at d
  · rw [R]
    linarith [t.depth, Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+r by positivity),
      log_card_nonneg I]
  all_goals exact_mod_cast Nat.card_pos.ne'

omit [DecidableEq D] [Fintype α] [Algebra k qbar] in
lemma cheap (t : Allowed D M r h)
    {W J : Type} [Fintype W] [Fintype J] [DecidableEq J]
    (C : Coord (W × D × J) (D × I) ℂ) :
    Allowed D (0 : α → Matrix J J k) r h where
  dim := by
    have d := t.dim
    rw [Nat.card_eq_fintype_card, ← C.card, ← Nat.card_eq_fintype_card, Nat.card_prod] at d
    have : 0 < Fintype.card (W × D × J) := C.card.symm ▸ Fintype.card_pos
    obtain ⟨w,p⟩ := (Fintype.card_pos_iff.mp this).some
    have : Nonempty W := ⟨w⟩
    have : Nonempty (D × J) := ⟨p⟩
    rw [Nat.cast_mul, Real.log_mul] at d
    · linarith [log_card_nonneg W]
    all_goals exact_mod_cast Nat.card_pos.ne'
  depth := t.depth
  size := by
    change affineHeight (0 : α × J × J → k) ≤ h
    rw [affineHeight_zero]
    exact (log_card_nonneg _).trans t.dim
  stops := by
    intro w hw; cases w <;> simp_all

end Allowed

namespace Paths.Ready

lemma comparison [Nonempty D] [Nonempty I]
    {ω : α → Ω[A⁄k]} {σ : k →+* ℂ} {g : Tests a} {p : Paths g σ}
    (s : p.Ready ω h)
    (e : Regime k α B h P) (t : Allowed D M r h)
    (ht : TaylorBound ω a B)
    (hr : 1 + log r ≤ B) (hc : B^2 ≤ R D r ^ c)
    (i : D ≃ Sheet T.Y a) {x y : k} (w : K.Packet T.Z x y B)
    (ha : A.z a ∈ ({x,y} : Set k)) (v : Sol σ qbar)
    {W J : Type} [Fintype W] [Fintype J] [DecidableEq W] [DecidableEq J]
    (C : Coord (W × D × J) (D × I) ℂ) {τ : ℝ}
    (pass : Passes ω M i g v C.mat C.inv τ) :
    S.Comparison P (R D r) c p.scene ((port ω t.stops i w).map v.toRingHom) C τ := by
  have t' := t.cheap C
  exact ⟨_, inferInstance, _,
    p.extend ω t'.stops i w v (s.growth e t' i w v),
    p.extend ω t.stops i w v (s.growth e t i w v),
    width_port w e t',
    (light_port i w e t' ht ha hr hc {a} (by simp)).arch _,
    rfl,
    p.cheap ω i v,
    p.low ω M i v t.stops C pass⟩

end Paths.Ready

/-- Make room for packet costs by shrinking the box. -/
private lemma scales (N : ℕ) (hN : 1 ≤ N) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℝ in atTop,
      ∃ h : ℝ, 2 ≤ P^δ ∧ P^δ ≤ h ∧ (3 * P^δ)^N ≤ h ∧
        h^4 ≤ Real.sqrt (√P) ∧ C ≤ h := by
  let δ := (1/16 : ℝ) / (2*N)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 3),
    (tendsto_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).eventually (eventually_ge_atTop C)]
    with P hP h3 hC
  change 3 ≤ P^δ at h3
  have le : (3 * P^δ)^N ≤ P^(1/16:ℝ) := by
    rw [show 1/16 = δ * (↑(2*N : ℕ)) by unfold δ; push_cast; field_simp]
    rw [Real.rpow_mul_natCast hP.le, pow_mul, sq]
    gcongr
  refine ⟨_, by linarith, le_trans ?_ le, le, ?_, hC⟩
  · exact (show P^δ ≤ 3 * P^δ by linarith).trans (le_self_pow₀ (by linarith) (by omega))
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hP.le,
      ← Real.rpow_mul_natCast hP.le]
    norm_num

theorem archOpt [CurveTopo] [CurveConn] [Cover.WindowKit] [K.Kit]
    (o : Option KitPair) (run : Fitted o) : ArchOpt o := by
  intro k _ _ _ l A geo a b α _ ω σ γ ga gb ε H₀ hε
  let pa (τ) : Paths ga τ := (Paths.nonempty geo ga).some
  let pb (τ) : Paths gb τ := (Paths.nonempty geo gb).some
  let menu := Set.range (fun τ => (pa τ).scene) ∪ Set.range (fun τ => (pb τ).scene)
  have mf : menu.Finite := (Set.finite_range _).union (Set.finite_range _)
  let Δ := algebraMap k qbar (A.z a - A.z b)
  -- Pick constants.
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ h, C ≤ h →
      H₀ ≤ h ∧ (Module.finrank ℚ k : ℝ) ≤ h ∧ 1 + (Fintype.card α : ℝ) ≤ h ∧
      (∀ τ, (pa τ).Ready ω h) ∧ (∀ τ, (pb τ).Ready ω h) :=
    eventually_atTop.mp <| (eventually_ge_atTop _).and <|
      (eventually_ge_atTop _).and <| (eventually_ge_atTop _).and <|
      (eventually_all.mpr (fun τ => (pa τ).eventual_ready ω)).and
        (eventually_all.mpr (fun τ => (pb τ).eventual_ready ω))
  obtain ⟨ca,ha⟩ := eventual_taylor ω a
  obtain ⟨cb,hb⟩ := eventual_taylor ω b
  obtain ⟨N,hpacket,hN,hbase⟩ := ((select_packet o geo a b).and
    ((eventually_ge_atTop 1).and ((tendsto_pow_atTop_atTop_of_one_lt
      (show (1:ℝ)<2 by norm_num)).eventually
        (eventually_ge_atTop (max 100 (max ca cb)))))).exists
  obtain ⟨δ,hδ,sc⟩ := scales N hN C
  obtain ⟨c,start,fields⟩ := ((run (pa σ).scene (shadow γ) menu mf Δ ε hε (N*2)).and
    (Tower.eventually_field geo a b)).exists
  refine ⟨c,δ,hδ,?_⟩
  filter_upwards [sc,start] with P hs go
  obtain ⟨h,lo,widen,cost,prec,hCh⟩ := hs
  obtain ⟨h₀,hd,halpha,ra,rb⟩ := hC h hCh
  intro T gal D I _ _ _ _ _ M r t₀ ia v L hL
  have : Nonempty D := gal.nonempty.map ia.symm
  have t := t₀.mono widen
  let B := R D r ^ N
  have two := two_le_R D r
  have pos : 0 ≤ R D r := by linarith
  have Bs : max 100 (max ca cb) ≤ B :=
    hbase.trans (pow_le_pow_left₀ (by norm_num) two _)
  rw [max_le_iff, max_le_iff] at Bs
  have e : Regime k α B h P := ⟨hd, halpha, Bs.1,
    (pow_le_pow_left₀ pos (t₀.R_le lo) _).trans cost, prec⟩
  have hr : 1 + log r ≤ B := by
    refine le_trans ?_ (le_self_pow₀ (by linarith : 1 ≤ R D r) (by omega : N ≠ 0))
    rw [R]
    have logle : log r ≤ log (1+r) := by
      cases r
      · simp
      exact Real.log_le_log (by positivity) (by linarith)
    linarith [log_card_nonneg D]
  have hc : B^2 ≤ R D r ^ (N*2) := le_of_eq (pow_mul ..).symm
  obtain ⟨w,seed⟩ := hpacket T gal D ia r
  have ta := ha B Bs.2.1
  have tb := hb B Bs.2.2
  -- Main call.
  obtain ⟨i,imem,hi⟩ := i_mem T.Y {a} v.toRingHom
  have sel := go (R D r) two v.toRingHom i hi _ imem
    (width_main e t) (width_port w e t) (port ω t.stops ia w)
    (light_port ia w e t ta (by simp) hr hc _ (by simp))
    (prepared_port ia w e t rfl hc)
    ((pa σ).extend ω t.stops ia w v ((ra σ).growth e t ia w v))
    L hL
  rw [Paths.target] at sel
  apply Select.push _ sel
  · intro p hp
    rw [recipeGate, ← seed p hp]
    rfl
  rintro H ⟨ins,sens,shift⟩
  obtain ⟨fa,fb⟩ := fields T gal D ia r
  refine ⟨⟨fa, ins, ?_⟩, fb, B, h, w, e, widen, h₀, ?_⟩
  · intro τ v W J _ _ _ _ C η hC hη pass
    exact sens (pa τ).scene (.inl (Set.mem_range_self τ)) v.toRingHom C hC η hη
      ((ra τ).comparison e t ta hr hc ia w (by simp) v C pass)
  · intro ib Q hQ ι _ d m hm
    obtain ⟨H',size,finite,infty⟩ := shift (split T.Y {a,b})
      (split_mono _ (by simp)) (base_mem _ _ _)
      (port ω t.stops ib w)
      (light_port ib w e t tb (by simp) hr hc _ (by simp)) Q hQ d m hm
    refine ⟨H',size,finite,?_⟩
    intro τ v x hx G hG W J _ _ _ _ C hC η hη pass
    exact infty (pb τ).scene (.inr (Set.mem_range_self τ)) v.toRingHom x hx G hG C hC η hη
      ((rb τ).comparison e t tb hr hc ib w (by simp) v (C.comp G) pass)

theorem Arch.assemblyStep [CurveTopo] [CurveConn] [Cover.WindowKit] [K.Kit]
    (run : S.Engine) : Arch :=
  archOpt none run

theorem ArchSmart.assemblyStep [CurveTopo] [CurveConn] [Cover.WindowKit] [K.Kit]
    (ks : K.Smart) (gs : S.Smart) : ArchSmart := by
  obtain ⟨f,hf⟩ := ks
  obtain ⟨g,hg⟩ := gs
  exact ⟨⟨f,hf,g⟩, archOpt _ hg⟩

end OAI.NumberTheory.Transcendence.Exponential.RR.F
