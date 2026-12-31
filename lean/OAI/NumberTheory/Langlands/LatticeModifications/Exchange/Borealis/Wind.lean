module
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Arctic

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.WinterClub.Winter

/-!
# Interior rays and positions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum Filter Rink
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section Rays

variable {F : Face} {a : ℚ} {w v : Qty}

/-- A ray strictly outpacing unit fee. -/
structure Wind (F : Face) (a : ℚ) (v : Qty) : Prop where
  support : F.supports v
  strict : ∀ i ∈ F, 0 < v i
  speed : 1 < XP.cap F a v

theorem white_add (hw : F.White w) (hv : F.White v) : F.White (w + v) :=
  ((XP.live_zero zero_lt_one hw).add (XP.live_zero zero_lt_one hv)).white

theorem white_smul (hw : F.White w) {q : ℚ} (hq : 0 < q) : F.White (q • w) :=
  ((XP.live_zero zero_lt_one hw).scale hq).white

theorem white (hw : F.supports w) (hw' : ∀ i ∈ F, 0 < w i) : F.White w where
  supports := hw
  nonneg i := by
    by_cases hi : i ∈ F
    · exact (hw' _ hi).le
    · exact (hw _ hi).ge
  positive r hr := by
    obtain ⟨⟨i,k⟩,hi,rfl⟩ := Finset.mem_image.mp hr
    exact ⟨k, hw' _ hi⟩

theorem cap_smul (F : Face) (a : ℚ) (q : ℚ) (v : Qty) :
    XP.cap F a (q • v) = q * XP.cap F a v := by
  simp [XP.cap, ← Finset.mul_sum, mul_left_comm]

theorem amplify (hf : F.Nonempty) (ha : 0 < a) (hv : F.supports v) (hp : ∀ i ∈ F, 0 < v i) :
    ∃ q : ℚ, 0 < q ∧ Wind F a (q • v) := by
  have h : 0 < XP.cap F a v := mul_pos ha (Finset.sum_pos hp hf)
  have pos := div_pos (by norm_num : (0 : ℚ) < 2) h
  refine ⟨_, pos, fun i hi => by simp [hv _ hi], fun i hi => mul_pos pos (hp _ hi), ?_⟩
  rw [cap_smul, div_mul_cancel₀ _ h.ne']
  norm_num

theorem wind (hf : F.Nonempty) (ha : 0 < a) : ∃ v, Wind F a v := by
  classical
  obtain ⟨q,hq,h⟩ := amplify (v := fun i => if i ∈ F then 1 else 0) hf ha
    (fun i hi => by simp [hi]) (fun i hi => by simp [hi])
  exact ⟨_, h⟩

theorem Wind.white (h : Wind F a v) : F.White v :=
  Borealis.white h.support h.strict

private theorem eventually_affine (x : ℚ) {y : ℚ} (hy : 0 < y) :
    ∀ᶠ n : ℚ in atTop, 0 < x + n * y :=
  (eventually_gt_atTop (-x / y)).mono fun _ hn => neg_lt_iff_pos_add'.mp ((div_lt_iff₀ hy).mp hn)

/-- For any horizontal intercept and fee offset, eventually
the whole interval of fees is live. -/
theorem Wind.live (h : Wind F a v) (hw : F.supports w) (s : ℚ) :
    ∀ᶠ n : ℚ in atTop, ∀ z, 0 ≤ z → z ≤ n + s → XP.Live F a (w + n • v) z := by
  have pos : ∀ᶠ n : ℚ in atTop, ∀ i ∈ F, 0 < (w + n • v) i :=
    (eventually_all_finset _).mpr fun i hi => eventually_affine _ (h.strict _ hi)
  filter_upwards [pos, eventually_affine (XP.cap F a w - s) (sub_pos.mpr h.speed)] with n hp he
  intro z hz hzn
  refine ⟨Borealis.white (hw.add (fun i hi => by simp [h.support i hi])) hp, hz, hzn.trans ?_⟩
  have eq : XP.cap F a (w + n • v) = XP.cap F a w + XP.cap F a (n • v) := by
    simp [XP.cap, Finset.sum_add_distrib, mul_add]
  rw [eq, cap_smul]
  linarith

end Rays

section
variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}

variable (x : Bare e F m c wide) (u : Paid e F m c t a pose)
variable {w v : Qty} {b z : ℚ}

theorem Bare.white (h : x.allows w) : F.White w := h.live

theorem Bare.ok (i : x.Eye) : x.allows i.w := ⟨i.ok.live, i.ok.sel⟩

theorem Bare.some : ∃ w, x.allows w :=
  let ⟨_,_,h⟩ := x.isOpen.some
  ⟨_, h.live, h.sel⟩

theorem Bare.add (h : x.allows w) (hv : F.White v) : x.allows (w + v) :=
  ⟨white_add (x.white h) hv, x.isOpen.add h (d := 0) hv⟩

theorem Paid.live (h : u.allows w b) : XP.Live F a w b := h.live

theorem Paid.add (h : u.allows w b) (g : XP.Live F a v z) :
    u.allows (w + v) (b + z) :=
  ⟨(u.live h).add g, u.isOpen.add h g⟩

theorem Paid.advance {w₀ : Qty} (h : Wind F a v) (hw : F.supports w)
    (g : u.allows w₀ b) (s : ℚ) :
    ∀ᶠ n : ℚ in atTop, ∀ z, b ≤ z → z ≤ n + s → u.allows (w + n • v) z := by
  filter_upwards [h.live (hw.sub (u.live g).white.supports) (s - b)] with n hn
  intro z hz he
  have ok := u.add g (hn (z - b) (by linarith) (by linarith))
  rwa [← add_assoc, add_sub_cancel, add_sub_cancel] at ok

theorem Paid.ray (h : Wind F a v) :
    ∀ᶠ n : ℚ in atTop, u.allows (n • v) n := by
  obtain ⟨w,b,g⟩ := u.isOpen.some
  filter_upwards [eventually_ge_atTop (show ℚ from b),
    u.advance h (w := 0) (fun _ _ => rfl) g 0] with n hn g
  simpa using g n hn (by simp)

theorem Bare.advance (h : Wind F a v) (hw : F.supports w) :
    ∀ᶠ n : ℚ in atTop, x.allows (w + n • v) := by
  obtain ⟨w₀,g⟩ := x.some
  filter_upwards [h.live (hw.sub (x.white g).supports) 0,
    eventually_ge_atTop 0] with n hn hz
  have ok := x.add g (hn 0 le_rfl (by simpa using hz)).white
  rwa [← add_assoc, add_sub_cancel] at ok

theorem Bare.ray (h : Wind F a v) :
    ∀ᶠ n : ℚ in atTop, x.allows (n • v) := by
  simpa using x.advance h (w := 0) (fun _ _ => rfl)

end

open WinterClub

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}
variable {H : Face} {wide' : Qty → Prop} {M : Type} [GeneralizedBooleanAlgebra M]
variable (x : Bare e F m c wide) (u : Paid e F m c t a pose) (y : Bare e H m c wide')
variable (d : Deal y.hall x.hall M) (g : Game u.hall y.hall M (Option F))
variable {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
variable (q : Geography W) (area : M → ℝ) (s : ℕ → ℕ)

/-- Arrows offered by a payment at a real fee (necessarily rational). -/
def ramp : Ramp x.hall u.hall := fun i z k f =>
  ∃ σ : Slip x u i k, (u.rate k : ℝ) = z ∧ f = σ.incl

theorem Bare.offer (i : x.Eye) (b : ℚ) (ok : u.allows i.w b) :
    ∃ k e, ramp x u i b k e := by
  obtain ⟨k,σ,v⟩ := x.lift u i b ok
  exact ⟨_, _, σ, congrArg (fun q : ℚ => (q : ℝ)) v, rfl⟩

def needle (F : Face) (w : Qty) (z : ℝ) : Option F → ℂ
  | none => z
  | some i => ((w i : ℝ) : ℂ)

abbrev position (i : x.Eye) (z : ℝ) := needle F i.w z

abbrev span (i : x.Eye) := q.reach i.w

variable {x u y d g q area s}

namespace Watch

variable (h : Watch x u y d g q area s)
include h

theorem euler {i : x.Eye} {z} {k : u.Eye} {f} (hf : ramp x u i z k f) (Z) :
    ((u.hall.atom k).euler Z : ℂ) = MvPolynomial.eval (position x i z) (g.χ Z) := by
  obtain ⟨σ,rfl,_⟩ := hf
  rw [h.χ, position, ← σ.width]
  have eq : needle F k.w (u.rate k) = Lab.rc (Lab.qr (u.O.label k.p)) := by
    funext j; cases j <;> rfl
  rw [eq]
  exact ((h.night.movie u.finder).charge (a := u.scope) k Z).symm

theorem center (i : x.Eye) (z : ℝ) : position x i z g.i = z := by
  rw [h.i]
  rfl

theorem fee (i : x.Eye) (z : ℝ) :
    feeStep g (position x i z) = position x i 0 := by
  rw [feeStep, h.center, h.axis]
  funext j; cases j <;> simp [position, needle]

theorem base (i : x.Eye) :
    ∃ k f, ramp x u i 0 k f ∧ f.IsIso := by
  obtain ⟨k,σ,e⟩ := x.lift u i 0 (h.yaw (x.ok i))
  refine ⟨k, σ.incl, ⟨σ, ?_, rfl⟩, ?_⟩
  · change u.rate k = 0 at e
    simp [e]
  · rw [σ.incl_eq]
    exact ((h.night.wax u.finder).iso u.finder u.lens k e).seq (IsoA.hom_isIso _)

theorem rays (p : Option F → ℚ) (hp : 0 < p g.i) :
    ∃ v : Option F → ℚ, ∀ᶠ t : ℚ in atTop, ∃ i k e, ramp x u i (p g.i) k e ∧
      position x i (p g.i) = fun j => ((p + t • v) j : ℂ) := by
  classical
  obtain ⟨v,hv⟩ := wind h.right h.aperture
  let w : Qty := fun c => if hc : c ∈ F then p (some ⟨c,hc⟩) else 0
  have hw : F.supports w := fun _ hi => dite_eq_right hi
  obtain ⟨w₀, hw₀⟩ := x.some
  let v' : Option F → ℚ
    | none => 0
    | some i => v i
  refine ⟨v', ?_⟩
  filter_upwards [x.advance hv hw, u.advance hv hw (h.yaw hw₀) 0,
    eventually_ge_atTop (p g.i)] with t gx gu ht
  obtain ⟨i,ei,_⟩ := (h.dayX.movie x.finder).wide (a := x.scope) gx
  obtain ⟨k,e,pay⟩ := x.offer u i (p g.i) (ei.symm ▸ gu _ hp.le (by simpa using ht))
  refine ⟨_, _, _, pay, ?_⟩
  rw [position, ei, h.i]
  funext j; cases j <;> simp [v', needle, w]

end Watch
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
