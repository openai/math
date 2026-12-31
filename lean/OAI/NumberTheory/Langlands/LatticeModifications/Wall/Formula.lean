module

public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Normal formulas for symbolic measurements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  (Q : Counter S σ) (p : Regalia S.Panel)
  (u : S.Panel → σ → ℝ)

/-- Center normal polynomial in lifted step directions; argument is
in **relaxation** coordinates. -/
def npoly (d : Q.E) : Q.desk.Poly :=
  p.normal (fun i => Q.desk.deriv (Q.hor (u i))) (Q.desk.deriv (Q.desk.v d))

lemma npoly_zero :
    Q.npoly p u 0 = p.normal (fun i => Q.desk.deriv (Q.hor (u i))) 0 := by
  rw [npoly,v_apply,map_zero,map_zero,Desk.deriv,map_zero,map_zero]

/-- A report for a chosen part of the exceptional divisor.
`r` measures the chosen color. In the creation case (`maker`) we need
a formula on the complementary divisor too. -/
structure Report (maker : Prop) (r : ℚ) (s : Q.desk.Script) (v w : Q.E) : Prop where
  win : Q.desk.Formula s [v] (r • Q.npoly p u 0)
  other : maker → Q.desk.Formula s [w] (Q.npoly p u 0 - Q.npoly p u v)

variable {Q p u} {maker : Prop} {r : ℚ}
  {s : Q.desk.Script} {v w : Q.E}

/-- Move to a smaller winner in the trace case. -/
lemma Report.smaller (h : Q.Report p u maker r s v w)
    {v' w' : Q.E} (le : VDivR.Eff (Q.costs.eCost v - Q.costs.eCost v')) :
    Q.Report p u False r s v' w' := by
  have d := (Q.costs.dom_iff v' v).mpr ⟨1,by simpa⟩
  exact ⟨h.win.mono (by simpa),False.elim⟩

variable {P : Counter S σ} {f : Q.desk.Hom P.desk}

lemma poly_npoly (hf : ∀ y, f.route.vec (Q.hor y) = P.hor y) (d) :
    f.poly (Q.npoly p u d) = P.npoly p u (f.depth d) := by
  rw [npoly, ← AlgHom.coe_toRingHom, Regalia.map_normal, npoly]
  simp [Function.comp_def, hf, f.v]

lemma Report.transport (h : Q.Report p u maker r s v w)
    (hf : ∀ y, f.route.vec (Q.hor y) = P.hor y) :
    P.Report p u maker r (f.script s) (f.depth v) (f.depth w) where
  win := by simpa [poly_npoly hf,map_rat_smul] using f.formula h.win
  other b := by simpa [poly_npoly hf] using f.formula (h.other b)

lemma Map.Good.hom_horizontal {f : Q.Map P} (h : f.Good) (health : P.Healthy)
    (e : f.base = LinearMap.id) (y) :
    (h.deskHom health).route.vec (Q.hor y) = P.hor y := by
  have d : f.wd y = y := by unfold Map.wd; rw [e]; exact Map.wd_id (P:=Q) y
  change f.vec _ = _
  rw [Map.vec_hor,d]

lemma Map.Good.hom_top {f : Q.Map P} (h : f.Good) (health : P.Healthy)
    (e : f.fee (VDivR.scalar _) = VDivR.scalar _) :
    (h.deskHom health).depth Q.desk.top = P.desk.top := by
  change h.depth health Q.costs.scalar = P.costs.scalar
  exact health.full.eCost_inj (by simp [h.eCost_depth,e])

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Lab

variable {R : Roster} {S : Shape R} {σ : Type}

/-- Chosen lifts of step-line directions. -/
def Dial.Lifts (d : Dial S σ)
    (u : S.Panel → σ → ℝ) :=
  ∀ j, d.width (u j) = Regalia.kronecker j

namespace Ordnance

variable [Finite σ]

/-- A measurement together with two complementary vertical depths. -/
structure Award (A : Ordnance S) (d : Dial S σ) where
  X : A.Rig
  v : ((A.alcove d).q X).E
  w : ((A.alcove d).q X).E
  s : ((A.alcove d).q X).desk.Script

namespace Award

variable {A : Ordnance S} {d : Dial S σ} (g : A.Award d)

abbrev Q := (A.alcove d).q g.X

def fee : VDivR g.X.farm.param := g.Q.costs.eCost g.v

def inspect (μ : (A.alcove d).Stamp) : ℂ := μ g.X g.s

structure Valid (n : ℕ+) : Prop where
  active : (A.alcove d).shelf.Active g.X
  eligible : g.Q.dir.Eligible g.s
  sum : g.v + g.w = (n:ℕ) • g.Q.desk.top

structure Star (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) : Prop where
  win : g.Q.desk.Formula g.s [g.v] (g.Q.npoly p u 0)
  other : g.Q.desk.Formula g.s [g.w] (g.Q.npoly p u 0 - g.Q.npoly p u g.v)

def Cheap (t : RateTag) (b : ℝ) (y : σ → ℝ) :=
  g.Q.dir.Cheap g.s t b (g.Q.hor y)

abbrev Report (p : Regalia S.Panel) (u : S.Panel → σ → ℝ)
    (maker : Prop) (r : ℚ) :=
  g.Q.Report p u maker r g.s g.v g.w

lemma fee_eff : VDivR.Eff g.fee := g.Q.costs.eff _

variable {g} {n : ℕ+} {p : Regalia S.Panel}
    {u : S.Panel → σ → ℝ}

lemma star_iff : g.Star p u ↔ g.Report p u True 1 :=
  ⟨fun h => ⟨by simpa using h.win,fun _ => h.other⟩,
    fun h => ⟨by simpa using h.win,h.other True.intro⟩⟩

lemma Valid.domain (h : g.Valid n) : (A.alcove d).shelf.Domain g.X g.s :=
  ⟨h.active,h.eligible⟩

lemma Valid.complement (h : g.Valid n) :
    (n:ℕ) • VDivR.scalar _ - g.fee = g.Q.costs.eCost g.w := by
  have e := congrArg g.Q.costs.eCost h.sum
  rw [map_add,map_nsmul] at e
  apply sub_eq_of_eq_add'
  exact (e.trans (congrArg ((n:ℕ) • ·) (Costs.eCost_scalar (C := g.Q.costs)))).symm

lemma Valid.covers (h : g.Valid n) : Collapse.Dom g.Q.desk.top (g.v + g.w) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le n.2
  change (n:ℕ) = 1+k at e
  exact ⟨1,k • g.Q.desk.top, by rw [one_smul,h.sum,e,add_smul,one_smul]⟩

section Push
variable {Y : A.Rig} {hX : (A.alcove d).shelf.Active g.X}
  {hY : (A.alcove d).shelf.Active Y}
  (k : ((A.alcove d).quote g.X hX).Leg ((A.alcove d).quote Y hY) Eq LinearMap.id)

/-- Carry award along a leg. For validity use a scalar-preserving leg. -/
def push : A.Award d := ⟨Y,k.hom.depth g.v,k.hom.depth g.w,k.hom.script g.s⟩

lemma push_fee :
    (push k).fee = k.map.fee g.fee :=
  k.good.eCost_depth hY.healthy g.v

lemma Valid.push (h : g.Valid n)
    (top : k.map.fee (VDivR.scalar _) = VDivR.scalar _) : (push k).Valid n where
  active := hY
  eligible := k.eligible h.eligible
  sum := by
    let F : g.Q.desk.Hom _ := k.hom
    have e := congrArg F.depth h.sum
    rw [map_add,map_nsmul] at e
    exact e.trans (congrArg ((n:ℕ) • ·) (k.good.hom_top hY.healthy top))

lemma Valid.push_inspect (h : g.Valid n) {μ} (t : (A.alcove d).Trusted μ) :
    (Award.push k).inspect μ = g.inspect μ := by
  have h₁ := t.selfBelow (.refl _) k h.eligible
  have e : (Quote.Leg.refl ((A.alcove d).quote g.X hX)).hom = .id _ :=
    Counter.Map.deskHom_id hX.healthy
  erw [one_mul,e,Desk.Hom.script_id] at h₁
  exact h₁

lemma Report.push {m} {r} (h : g.Report p u m r) :
    (push k).Report p u m r :=
  h.transport (f := k.hom) (k.good.hom_horizontal hY.healthy k.base)

lemma Star.push (h : g.Star p u) : (push k).Star p u :=
  star_iff.mpr ((star_iff.mp h).push k)

lemma Cheap.push {t} {b} {y} (h : g.Cheap t b y) :
    (push k).Cheap t b y := by
  let F := k.hom
  have e : F.route.vec (g.Q.hor y) = (Award.push k).Q.hor y :=
    k.good.hom_horizontal hY.healthy k.base y
  rw [Cheap, ← e]
  exact h.pass k.pass

end Push

section Clip

abbrev clip (g : A.Award d) (v w : g.Q.E) : A.Award d :=
  ⟨g.X,v,w,g.s⟩

/-- Clip to any smaller effective fee, without changing the script; in
particular, without changing cost or inspection value. -/
lemma Valid.clip_exists (h : g.Valid n)
    {e} (he : VDivR.Eff e) (le : VDivR.Eff (g.fee - e)) :
    ∃ v w, (g.clip v w).Valid n ∧ (g.clip v w).fee = e := by
  have H : g.Q.costs.Full := h.active.healthy.full
  obtain ⟨k,hk⟩ := H.range_eCost le
  obtain ⟨v,hv⟩ := H.range_eCost he
  have eq : v + k = g.v := H.eCost_inj <| by
    rw [map_add]
    exact (congrArg₂ (· + ·) hv hk).trans (add_sub_cancel ..)
  exact ⟨v,k+g.w,⟨h.active,h.eligible,
    (add_assoc v k g.w).symm.trans ((congrArg (· + g.w) eq).trans h.sum)⟩,hv⟩

lemma Report.clip {m} {r} (h : g.Report p u m r) {v w}
    (le : VDivR.Eff (g.fee - (g.clip v w).fee)) :
    (g.clip v w).Report p u False r :=
  h.smaller le

end Clip

end Award

/-- A uniformly cheap path of awards, steady in value against every
trusted stamp, one for every positive integer depth parameter. -/
structure Anthem (A : Ordnance S) (d : Dial S σ) (y : σ → ℝ) (j : ℕ) where
  award : ℕ+ → A.Award d
  valid (n) : (award n).Valid n
  uniform : ∃ t : RateTag, t.j = j ∧ ∃ b, ∀ n, (award n).Cheap t b y
  steady {μ} : (A.alcove d).Trusted μ → ∀ n, (award n).inspect μ = (award 1).inspect μ

def Anthem.inspect {A : Ordnance S} {d : Dial S σ} {y} {j}
    (s : A.Anthem d y j) (μ : (A.alcove d).Stamp) :=
  (s.award 1).inspect μ

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
