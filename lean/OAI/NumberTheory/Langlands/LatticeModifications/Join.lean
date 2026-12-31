module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.RigLeg
public import OAI.NumberTheory.Langlands.LatticeModifications.Cape
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Combining and changing normal formulas

`Counter.Report.join`: symbolic proof of the marker upgrade. Bare
awards already carry formulas with the bare normal times a horizontal
factor (`weave`). For a finer depth divisor, assuming the excess
normal relation and bare overlap at plain weight, get the desired
normal product formulas (both varying factors).

`Brocade.Song` means this price and formulas realize a value on
all trusted stamps on every sufficiently high rig. Combine creator
songs by adding symbolic formulas over a fixed bare price.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk

open Collapse

variable {P : Desk} {s : P.Script} {d e : P.E} {a b : P.Poly}

lemma Formula.revise {r} (h : P.Formula s r a) (i : P.ZeroOn r (a-b)) :
    P.Formula s r b :=
  fun _ _ hs => (h hs).trans (i.cons _)

lemma Formula.restrict (h : P.Formula s [d] a) (he : Dom e d) :
    P.Formula s [e] a :=
  h.mono (by simpa)

lemma Formula.merge (h : P.Formula s [d] a) (i : P.Formula s [e] a) :
    P.Formula s [d+e] a := by
  intro p q hs
  refine .cover ⟨d+e,by simp,Dom.refl _⟩ ?_ ?_
  · exact (h hs).larger (by simp)
  · exact (i hs).larger (by simp)

lemma Formula.overlap (h : P.Formula s [d] a) (i : P.Formula s [e] b) (hs : P.Sound s) :
    P.ZeroOn [d,e] (a-b) := by
  refine .byScript hs (by simp) fun f q hq => ?_
  exact ((h hq).symm.larger (by simp)).trans ((i hq).larger (by simp))

lemma script_pair (cov : Dom P.top (d+e)) (overlap : P.ZeroOn [d,e] (a-b)) :
    ∃ t : P.Script, P.Sound t ∧ P.Formula t [d] a ∧ P.Formula t [e] b := by
  have z : P.Sound [(d,a),(e,b)] := by
    refine ⟨by simpa,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]

    rintro _ _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rw [sub_self]; exact .zero _
    · exact overlap
    · exact overlap.symm.larger (by simp)
    · rw [sub_self]; exact .zero _
  exact ⟨_,z,fun _ _ h => z.self h (by simp), fun _ _ h => z.self h (by simp)⟩

/-- To compare three scripts by addition it suffices to add their
formulas on a common two-term cover. -/
lemma blend_one {t w : P.Script} {c f : P.Poly} (cov : Dom P.top (d+e))
    (ha : P.Formula t [d] a) (hb : P.Formula w [d] b)
    (hp : P.Formula s [d] (a+b))
    (hc : P.Formula t [e] c) (hf : P.Formula w [e] f)
    (hq : P.Formula s [e] (c+f)) :
    P.Blend s t 1 w := by
  intro v x y m n l hm hn hl
  rw [one_smul]
  have H {u i j} (hi : P.Formula t [u] i) (hj : P.Formula w [u] j)
      (h : P.Formula s [u] (i+j)) : P.ZeroOn [u,v,x,y] (m-(n+l)) := by
    refine ((h hm).larger (by simp)).trans (.symm ?_)
    rw [add_sub_add_comm]
    exact ((hi hn).larger (by simp)).add ((hj hl).larger (by simp))
  exact .cover ⟨v,by simp,(P.dom_top v).trans cov⟩ (H ha hb hp) (H hc hf hq)

end OAI.NumberTheory.Langlands.LatticeModifications.Desk

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open Collapse MvPolynomial

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {p q r : Regalia S.Panel} {u : S.Panel → σ → ℝ}
  {d e : Q.E} {s t : Q.desk.Script}

lemma Report.overlap (h : Q.Report p u True 1 s d e) (hs : Q.desk.Sound s) :
    Q.desk.ZeroOn [d,e] (Q.npoly p u d) := by
  simpa using h.win.overlap (h.other trivial) hs

lemma report_add (cov : Dom Q.desk.top (d+e))
    (add : r.poly = p.poly + q.poly)
    (h : Q.Report p u True 1 s d e) (i : Q.Report q u True 1 t d e)
    (hs : Q.desk.Sound s) (ht : Q.desk.Sound t) :
    ∃ w, Q.desk.Sound w ∧ Q.Report r u True 1 w d e ∧ Q.desk.Blend w s 1 t := by
  have plus (x) : Q.npoly r u x = Q.npoly p u x + Q.npoly q u x := by
    simp [npoly,Regalia.normal,add]
  obtain ⟨w,hw,left,right⟩ := Desk.script_pair (a := Q.npoly r u 0)
    (b := Q.npoly r u 0 - Q.npoly r u d) cov (by
      rw [sub_sub_cancel,plus]
      exact (h.overlap hs).add (i.overlap ht))
  refine ⟨w,hw,⟨by simpa,fun _ => right⟩,Desk.blend_one cov h.win i.win
    (by simpa [plus] using left) (h.other trivial) (i.other trivial) ?_⟩
  rw [← add_sub_add_comm, ← plus, ← plus]
  exact right

lemma report_zero (cov : Dom Q.desk.top (d+e)) (hp : p.poly = 0)
    (u : S.Panel → σ → ℝ) :
    ∃ w, Q.desk.Sound w ∧ Q.Report p u True 1 w d e ∧ Q.desk.Blend w w 1 w := by
  obtain ⟨w,hw,left,right⟩ := Desk.script_pair (a:=0) (b:=0) cov (by rw [sub_self]; exact .zero _)
  have z (x) : Q.npoly p u x = 0 := by simp [npoly,Regalia.normal,hp]
  exact ⟨w,hw,⟨by simpa [z],fun _ => by simpa [z]⟩,
    Desk.blend_one cov left left (by simpa) right right (by simpa)⟩

lemma Report.convert_win (h : Q.Report p u False 1 s d e)
    {c r : ℚ} (ne : c ≠ 0)
    (z : Q.desk.ZeroOn [d] (c • Q.npoly p u 0 - r • Q.npoly q u 0)) :
    Q.Report q u False (r / c) s d e := by
  refine ⟨h.win.revise ?_,False.elim⟩
  rw [one_smul,div_eq_inv_mul,mul_smul]
  nth_rw 1 [← inv_smul_smul₀ ne (Q.npoly p u 0)]
  rw [← smul_sub,Algebra.smul_def]
  exact z.mul _

private lemma sub_dvd {τ K : Type} [CommRing K] [Algebra ℚ K]
    (x y : τ → K) (z : K) (h : ∀ i, z ∣ x i - y i)
    (p : MvPolynomial τ ℚ) :
    z ∣ aeval x p - aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X p i hp =>
    rw [map_mul,map_mul,aeval_X,aeval_X,
      show _ * x i - _ * y i =
        (aeval x p - aeval y p) * x i + aeval y p * (x i - y i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

lemma dvd_npoly_sub (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) (d e : Q.E) :
    Q.desk.deriv (Q.desk.v e) ∣ Q.npoly p u (d+e) - Q.npoly p u d := by
  apply sub_dvd
  rintro (_ | i)
  · change _ ∣ Q.desk.deriv (Q.desk.v (d+e)) - Q.desk.deriv (Q.desk.v d)
    simp [v_apply,Desk.deriv]
  · simp

private lemma switch_poly (p : Regalia S.Panel) (u : S.Panel → σ → ℝ) (d : Q.E)
    {l b} (h : Q.desk.ZeroOn (e :: l) b) :
    Q.desk.ZeroOn l (Q.npoly p u (d+e) * b - Q.npoly p u d * b) := by
  obtain ⟨a,ha⟩ := dvd_npoly_sub p u d e
  rw [← sub_mul,ha,mul_assoc]
  exact .factor (h.mul _)

private lemma join_poly {v w : Q.E}
    (hp : Q.desk.ZeroOn [v+w,e] (Q.npoly p u (v+w)))
    (hq : Q.desk.ZeroOn [w] (Q.npoly q u v)) :
    Q.desk.ZeroOn [e]
      (Q.npoly p u v * Q.npoly q u v - Q.npoly p u (v+w) * Q.npoly q u 0) := by
  refine (switch_poly (e:=w) p u v (hq.larger (by simp))).symm.trans ?_
  rw [mul_comm,mul_comm _ (Q.npoly q u 0)]
  nth_rw 1 [← zero_add v]
  apply switch_poly
  refine .mono ?_ hp
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl)
  · exact ⟨_,Or.inl rfl,Dom.left ..⟩
  · exact ⟨_,Or.inr rfl,Dom.refl _⟩

/-- Upgrade the maker formula when the selected divisor
is split into `v` (new selected divisor) and `w` (excess).
`p` is the bare normal polynomial;
`q` is the auxiliary normal factor. -/
lemma Report.join {g : MvPolynomial S.Panel ℚ} {v w : Q.E}
    (h : Q.Report (p.weave g) u True 1 s (v+w) e)
    (hp : Q.desk.ZeroOn [v+w,e] (Q.npoly p u (v+w)))
    (hq : Q.desk.ZeroOn [w] (Q.npoly q u v))
    (graph : q.normal X 0 = g) (maker : r.poly = p.poly * q.poly) :
    Q.Report r u True 1 s v (w+e) := by
  have bare (x) : Q.npoly (p.weave g) u x = Q.npoly p u x * Q.npoly q u 0 := by
    rw [npoly,npoly_zero,npoly,p.weave_normal,← graph, ← AlgHom.coe_toRingHom,
      Regalia.map_normal]
    simp [Function.comp_def]
  have total (x) : Q.npoly r u x = Q.npoly p u x * Q.npoly q u x := by
    simp [npoly,Regalia.normal,maker]
  have win := h.win
  rw [bare, one_smul] at win
  refine ⟨by rw [one_smul,total]; exact win.restrict (Dom.left ..), fun _ => ?_⟩
  rw [total,total]
  refine ((win.restrict (Dom.right ..)).revise ?_).merge ((h.other trivial).revise ?_)
  · rw [sub_sub_cancel]
    exact hq.mul _
  · rw [bare,bare,sub_sub_sub_cancel_left]
    exact join_poly hp hq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Filter Ordnance

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
    {A : Ordnance S} {d : Dial S σ}

namespace Ordnance

/-- Value and cost prescription for a script. -/
structure Verse (A : Ordnance S) (d : Dial S σ) where
  value : (A.alcove d).Stamp → ℂ
  rates : RateTag → ℝ → (σ → ℝ) → Prop

structure Verse.Paid (v : A.Verse d) (g : A.Award d) : Prop where
  read μ : (A.alcove d).Trusted μ → g.inspect μ = v.value μ
  cost {t r y} : v.rates t r y → g.Cheap t r y

def raw (f : (A.alcove d).Stamp → ℂ) : A.Verse d :=
  ⟨f, fun _ _ _ => False⟩

lemma Verse.Paid.clip {v : A.Verse d} {g : A.Award d} (h : v.Paid g)
    (x y) : v.Paid (g.clip x y) :=
  ⟨h.read,h.cost⟩

end Ordnance

namespace Brocade

/-- A realization (script, price and report) on every sufficiently high rig. -/
def Song (m : Brocade S) (c : m.Seal A.D) (n : ℕ+)
    (u : S.Panel → σ → ℝ) (U : Set A.D.Stone)
    (p : Regalia S.Panel) (maker : Prop) (r : ℚ) (v : A.Verse d) :=
  ∀ᶠ X : A.Rig in atTop, ∃ x y s,
    let g : A.Award d := ⟨X,x,y,s⟩
    g.Valid n ∧ g.Report p u maker r ∧ m.Prices c n U g.X g.fee ∧ v.Paid g

variable {m : Brocade S} {c : m.Seal A.D} {n : ℕ+}
    {u : S.Panel → σ → ℝ} {U : Set A.D.Stone}
    {p : Regalia S.Panel} {maker : Prop} {r : ℚ} {v : A.Verse d}

lemma Song.of_award [PlateauAPI R] (tr : m.Trade A c n) (b : A.Body) (dv : d.Valid)
    (g : A.Award d) (hg : g.Valid n)
    (rep : g.Report p u maker r) (price : m.Prices c n U g.X g.fee)
    (paid : v.Paid g) :
    m.Song c n u U p maker r v := by
  filter_upwards [eventually_ge_atTop g.X] with X le
  obtain ⟨a⟩ := le
  let k := chamberLeg b dv a
  have top : k.map.fee (VDivR.scalar _) = VDivR.scalar _ := a.scalar
  refine ⟨_,_,_,hg.push k top,rep.push k,?_,?_,?_⟩
  · change m.Prices c n U X (Award.push k).fee
    rw [Award.push_fee]
    exact tr.up a price
  · exact fun μ h => (hg.push_inspect k h).trans (paid.read μ h)
  · exact fun h => (paid.cost h).push k

lemma Trade.priced_eventually (tr : m.Trade A c n) (h : A.D.Coin U) :
    ∀ᶠ X : A.Rig in atTop, ∃ e, m.Prices c n U X e := by
  obtain ⟨X,e,p⟩ := tr.issue h
  filter_upwards [eventually_ge_atTop X] with Y le
  obtain ⟨a⟩ := le
  exact ⟨_,tr.up a p⟩

lemma Song.restrict (h : m.Song c n u U p maker r v)
    (tr : m.Trade A c n) {V} (coin : A.D.Coin V) (sub : V ⊆ U) :
    m.Song c n u V p False r v := by
  filter_upwards [h,tr.priced_eventually coin] with X hx he
  obtain ⟨x,y,s,hg,rep,pr,paid⟩ := hx
  obtain ⟨e,he⟩ := he
  have le := tr.mono he pr sub
  obtain ⟨a,b,hg',eq⟩ := hg.clip_exists (tr.eff he) le
  rw [← eq] at le he
  exact ⟨_,_,_,hg',rep.clip le,he,paid.clip a b⟩

lemma Song.raw (h : m.Song c n u U p maker r v)
    {f} (e : ∀ μ, (A.alcove d).Trusted μ → v.value μ = f μ) :
    m.Song c n u U p maker r (raw f) := by
  filter_upwards [h] with X hx
  obtain ⟨x,y,s,hg,rep,pr,paid⟩ := hx
  exact ⟨_,_,_,hg,rep,pr,fun μ t => (paid.read μ t).trans (e μ t),False.elim⟩

lemma Song.exists_award (h : m.Song c n u U p maker r v) [NeBot (atTop : Filter A.Rig)] :
    ∃ g : A.Award d,
      g.Valid n ∧ g.Report p u maker r ∧ m.Prices c n U g.X g.fee ∧ v.Paid g := by
  obtain ⟨_,_,_,_,hg⟩ := h.exists
  exact ⟨_,hg⟩

lemma Trade.depth_unique {X : A.Rig}
    {x y a b : ((A.alcove d).q X).E}
    (tr : m.Trade A c n) (active : (A.alcove d).shelf.Active X)
    (p : m.Prices c n U X (((A.alcove d).q X).costs.eCost x))
    (q : m.Prices c n U X (((A.alcove d).q X).costs.eCost a))
    (e : x + y = a + b) : x = a ∧ y = b := by
  have h := active.healthy.full.eCost_inj (tr.unique p q)
  subst h
  have eq := congrArg ((A.alcove d).q X).costs.eCost e
  rw [map_add,map_add] at eq
  have ee := add_left_cancel eq
  exact ⟨rfl,active.healthy.full.eCost_inj ee⟩

/-- All homogeneous scripts carrying both formulas at a priced depth are eligible. -/
def Sponsor (m : Brocade S) (A : Ordnance S) (d : Dial S σ)
    (c : m.Seal A.D) (n : ℕ+) :=
  ∀ {u} {p : Regalia S.Panel} {j}, p.Homog j → ∀ g : A.Award d, g.Report p u True 1 →
    (∀ {U}, m.Prices c n U g.X g.fee →
    (A.alcove d).shelf.Active g.X → g.Q.desk.Sound g.s →
    g.v + g.w = (n:ℕ) • g.Q.desk.top → g.Valid n)

variable {j : ℕ} {f g : (A.alcove d).Stamp → ℂ}


lemma Sponsor.add (sp : m.Sponsor A d c n) (tr : m.Trade A c n) {q r : Regalia S.Panel}
    (hr : r.Homog j) (sum : r.poly = p.poly + q.poly)
    (hf : m.Song c n u U p True 1 (raw f))
    (hg : m.Song c n u U q True 1 (raw g)) :
    m.Song c n u U r True 1 (raw (f + g)) := by
  filter_upwards [hf,hg] with X hf hg
  obtain ⟨x,y,s,i,rep,pr,paid⟩ := hf
  obtain ⟨a,b,t,k,rep',pr',paid'⟩ := hg
  have eq : x = a ∧ y = b :=
    tr.depth_unique i.active pr pr' (i.sum.trans k.sum.symm)
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨w,sound,rep'',blend⟩ :=
    Counter.report_add i.covers sum rep rep' i.eligible.sound k.eligible.sound
  have hw := sp hr ⟨X,x,y,w⟩ rep'' pr i.active sound i.sum
  refine ⟨_,_,_,hw,rep'',pr,fun μ trusted => ?_,False.elim⟩
  have e := trusted.blend i.active hw.eligible i.eligible k.eligible blend
  rw [one_mul] at e
  exact e.trans (congrArg₂ (· + ·) (paid.read μ trusted) (paid'.read μ trusted))

lemma Sponsor.zero (sp : m.Sponsor A d c n) (tr : m.Trade A c n)
    (b : A.Body) (dv : d.Valid) (coin : A.D.Coin U)
    (hp : p.poly = 0) :
    m.Song c n u U p True 1 (raw (0 : (A.alcove d).Stamp → ℂ)) := by
  filter_upwards [tr.priced_eventually coin] with X hx
  obtain ⟨e,he⟩ := hx
  let Q := (A.alcove d).q X
  have active := chamber_active b dv X
  have H : Q.costs.Full := active.healthy.full
  obtain ⟨x,rfl⟩ := H.range_eCost (tr.eff he)
  obtain ⟨y,hy⟩ := H.range_eCost (tr.below he)
  have sum : x + y = (n:ℕ) • Q.desk.top := H.eCost_inj <| by
    rw [map_add,map_nsmul,show Q.costs.eCost Q.desk.top = _ from Q.costs.eCost_scalar,hy]
    exact add_sub_cancel (Q.costs.eCost x) _
  have cov : Collapse.Dom Q.desk.top (x+y) := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le n.2
    change (n:ℕ) = 1+k at h
    rw [sum,h,add_smul,one_smul]
    exact .left ..
  obtain ⟨s,sound,rep,blend⟩ := Counter.report_zero cov hp u
  have hg : p.Homog 0 := by rw [Regalia.Homog,hp]; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hw := sp hg ⟨X,x,y,s⟩ rep he active sound sum
  refine ⟨_,_,_,hw,rep,he,fun μ trusted => ?_,False.elim⟩
  have eq := trusted.blend active hw.eligible hw.eligible hw.eligible blend
  rw [one_mul] at eq
  exact add_left_cancel (eq.symm.trans (add_zero _).symm)

lemma Sponsor.sum (sp : m.Sponsor A d c n) (tr : m.Trade A c n)
    (b : A.Body) (dv : d.Valid) (coin : A.D.Coin U)
    {ι : Type*} (s : Finset ι) (q : ι → Regalia S.Panel) (f : ι → (A.alcove d).Stamp → ℂ)
    (sum : p.poly = ∑ i ∈ s, (q i).poly)
    (degree : ∀ i ∈ s, (q i).Homog j)
    (h : ∀ i ∈ s, m.Song c n u U (q i) True 1 (raw (f i))) :
    m.Song c n u U p True 1 (raw (fun μ => ∑ i ∈ s, f i μ)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.sum_empty] at sum ⊢
    exact sp.zero tr b dv coin sum
  | @insert i s ne ih =>
    have hp : p.Homog j := by
      rw [Regalia.Homog,sum]
      exact (MvPolynomial.homogeneousSubmodule _ _ j).sum_mem degree
    simp only [Finset.sum_insert ne] at sum ⊢
    simp only [Finset.forall_mem_insert] at h degree
    exact sp.add (q:=⟨_⟩) tr hp sum h.1 (ih rfl degree.2 h.2)

end Brocade
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
