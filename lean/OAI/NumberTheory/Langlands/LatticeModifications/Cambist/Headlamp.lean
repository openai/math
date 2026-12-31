module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Halo

/-!
# From lounge geometry to an endpoint criterion for crossings
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

open Set

open Wall Gold

section
variable {R : Roster} {S : Wall.Shape R} {F : FieldOver R.toGround} {C : Scene S F}

/-- Every occupied positive-depth ball extends to some occupied ball
at any greater depth. This holds for families of balls around a set of centers. -/
def Extends (W : ℝ → Set C.Strings) : Prop :=
  ∀ ⦃h D : ℝ⦄ ⦃x : C.Strings⦄, 0 < h → h ≤ D → x ∈ W h →
    ∃ z ∈ W D, C.Near (.const h) x z

lemma extension {W : ℝ → Set C.Strings}
    {h D : ℝ} {x : C.Strings} (hh : 0 < h) (hD : h ≤ D) (hx : x ∈ W h) :
    ∃ H ∈ Icc h D, (Extends W → H = D) ∧ ∃ z ∈ W H, C.Near (.const h) x z := by
  by_cases ext : Extends W
  · exact ⟨_,⟨hD,le_rfl⟩,fun _ => rfl, ext hh hD hx⟩
  · exact ⟨_,⟨le_rfl,hD⟩,fun e => (ext e).elim, x, hx, .refl _ _⟩

variable {L : Type*} [MulAction R.JAllᵐᵒᵖ L]

lemma lens_endpoint {W : ℝ → Set C.Strings} {Z : Set L} {x : C.Strings} {l : L}
    {D r : ℝ} (hr : 0 ≤ r) (lt : r < lens W Z D x l) :
    ∃ h H : ℝ, r < h ∧ H ∈ Icc h D ∧ (Extends W → H = D) ∧
      ∃ z, C.Near (.const h) x z ∧ H ≤ lens W Z D z l := by
  obtain ⟨h,lh,le,j,label,mem⟩ := lens_lt_witness hr lt
  obtain ⟨H,hh,ext,z,hz,n⟩ := extension (hr.trans_lt lh) le mem
  refine ⟨_,_,lh,hh,ext,j • z, ?_, ?_⟩
  · simpa only [smul_inv_smul] using n.smul j
  · exact le_lens ((hr.trans_lt lh).trans_le hh.1) hh.2 j label (by rwa [inv_smul_smul])

end

open AG FieldSetup MGL Filigree

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p}

/-- Endpoint coverage for the unit toll function. The flag `full`
records when endpoints should always reach full depth. -/
def Endpoints (q : l.Quake) (full : Prop) (D : ℝ) (toll : q.Pair → ℝ) : Prop :=
  ∀ ⦃x r⦄, 0 ≤ r → r < toll x →
    ∃ h H : ℝ, r < h ∧ H ∈ Icc h D ∧ (full → H = D) ∧
      ∃ z, SameBall q x z h ∧ ∀ y, SameBall q y z H → H ≤ toll y

section

lemma lounge_endpoints {g : Rise l Unit} {L : Lounge g}
    (o : g.Ordinary) (m : (stage g).Mist L.W) (s : S.FanMap) (D : ℝ) :
    Endpoints (Filigree.peak g) (Extends L.W) D (L.toll s D) := by
  let := (l.setting Unit).action
  intro x r hr lt
  obtain ⟨h,H,lh,hh,ext,z,n,hz⟩ :=
    lens_endpoint (W:=L.W) (Z:=s.rootLabels l) (x:=fun _ => x.string false)
      (l:=fun _ => x.label) (D:=D) hr lt
  obtain ⟨a,ha⟩ :=
    (Scope.Quake.ordinary_complete (q:=Filigree.peak g) (o _) false).2 ⟨z (),x.label⟩
  have lab : a.label = x.label := congrArg Scope.Quake.Site.label ha
  have za : z = fun _ => a.string false :=
    funext fun _ => (congrArg Scope.Quake.Site.string ha).symm
  subst z
  refine ⟨_,_,lh,hh,ext,a,⟨lab.symm,n ()⟩,fun y hy => ?_⟩
  rw [Lounge.toll, hy.1, lab]
  exact (le_min le_rfl hz).trans
    (m.lens_ge _ (x := fun _ => y.string false) (fun _ => hy.2) D _)

variable {H : Bank l}

lemma Relay.endpoints [HaveLocale] (h : Relay H)
    {L : Lounge H.rise} {s : S.FanMap} {c : L.Seal}
    {r} (hl : L.weave.Ready r) (hm : (stage H.rise).Mist L.W) (hc : L.Aligned s c)
    (n : ℕ+) :
    Endpoints H.q (Extends L.W) (horizon H n) ((letter H L s c).toll n) := by
  unfold Mint.toll
  rw [← h.peak, funext (h.read hl hc n)]
  exact lounge_endpoints h.ordinary hm _ _

end

open Supply PIT Cuisine Mandate Sleeve Gold

def ends (q : l.Quake) (full : Prop) (D : ℝ) (f : q.Pair → ℝ) (H : ℝ) : Set q.Pair :=
  {z | (full → H = D) ∧ ∀ x, SameBall q x z H → H ≤ f x}

lemma Endpoints.bow
    {s : Spire l} {full : Prop} {D} {f g : s.q.Pair → ℝ}
    (endp : Endpoints s.q full D f)
    {u v θ a : ℝ} (hu : 0 < u) (hv : 0 < v)
    {b : Bool} {Ω : Set (Offset S.n K)}
    (pos : 0 < θ) (gap : a ≤ (v - u) * θ)
    (move : ∀ i ∈ Ω, ∀ ⦃d⦄, 0 < d → ∀ ⦃x y : s.q.Pair⦄,
      x.Link y s.w d (toward b i) → min (θ*d) (f x) ≤ g y) :
    Bow s a (fun x => u * f x) (fun y => v * g y) (!b) Ω (ends s.q full D f) := by
  refine ⟨u, θ, D, hu.le, pos, ?_, ?_⟩
  · intro H hH z hz x hx
    have le := hz.2 _ hx
    refine ⟨mul_le_mul_of_nonneg_left le hu.le, fun i hi y link => ?_⟩
    have tr := move i hi (div_pos hH.1 pos) (x:=x) (y:=y) (by
      cases b
      · exact link_inv link
      · exact link)
    rw [mul_div_cancel₀ _ pos.ne', min_eq_left le] at tr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left tr hv.le)
    rw [← le_sub_iff_add_le', ← sub_mul]
    apply (mul_le_mul_of_nonneg_right gap (div_pos hH.1 pos).le).trans
    rw [mul_assoc, mul_div_cancel₀ _ pos.ne']
  · intro ε hε x hx
    have hfx : 0 < f x := pos_of_mul_pos_right hx hu.le
    obtain ⟨h,H,lh,hh,ext,z,n,hz⟩ :=
      endp (le_max_left 0 (f x - ε/u)) (max_lt hfx (sub_lt_self _ (div_pos hε hu)))
    obtain ⟨hpos,hlt⟩ := max_lt_iff.mp lh
    refine ⟨_,⟨hpos.trans_le hh.1,hh.2⟩,_,⟨ext,hz⟩,_,⟨hpos,hh.1⟩,n,?_⟩
    rw [← sub_le_iff_le_add', ← mul_sub, ← le_div_iff₀' hu, sub_le_comm]
    exact hlt.le

variable {y : ℕ → S.QuakeShape} {P : Site l y} {H : Head P}

def Book.rims (e : Book H) (q : Policy H) (b : Bool) :=
  ends P.s.q (Extends q.lounge.W) e.scale (e.unit q b)

variable {q : Policy H} {e : Book H} {Ω : Worth.Mask S}

/-- Endpoint arcs in the direction needed to transport the payments of
a passage. In particular when `Extends q.lounge.W`, every eligible
endpoint has depth exactly the Book scale. -/
lemma Book.Posted.arc [HaveLocale] {W} (s : e.Posted q W)
    {b u u'} (nn : 0 ≤ u) (nn' : 0 ≤ u')
    (hp : q.passage b u u' Ω) :
    Arc P.s q.j
      (tune H false _ (e.ray false (bumps b u u' e.d false)))
      (tune H true _ (e.ray true (bumps b u u' e.d true)))
      (!b) Ω (e.rims q (!b)) := by
  have read (i z) : tune H i _ (e.ray i z) = fun x => (z : ℝ) * e.unit q i x :=
    funext fun x => by cases i <;> exact s.read _ z (x,x)
  rw [read, read]
  let U i := (bumps b u u' e.d i : ℝ)
  have hu i : 0 < U i := by
    apply Rat.cast_pos.mpr
    unfold bumps
    split <;> linarith [s.run]
  suffices Bow P.s q.j (fun x => U (!b) * e.unit q (!b) x)
      (fun x => U b * e.unit q b x) (!b) Ω (e.rims q (!b)) by cases b <;> exact this
  obtain ⟨θ,pos,gap,tr⟩ := s.toSigned.carries hp
  apply Endpoints.bow _ (hu _) (hu _) pos
  · apply gap.trans
    apply mul_le_mul_of_nonneg_right _ pos.le
    unfold U bumps
    rw [ite_eq_left rfl, ite_eq_right (by cases b <;> decide), ← Rat.cast_sub, ← Rat.cast_sub,
      Rat.cast_le]
    linarith [s.run]
  · exact fun i hi => tr i (subset_closure hi) e.n
  · obtain ⟨_,hl⟩ := s.ready
    exact s.relay.endpoints hl s.mist (s.aligned (!b)) e.n

lemma halo_of_kiln (fire : Kiln) : Halo := by
  intro K _ _ S p l y P I M _ _ H q e W Ω o r a c s w
    b u u' hp x stop stop' A m E c' slot
  have pos := s.shelf.pos
  refine crossing (L := o.yaw r a) w.radiance.valid pos ?_ stop stop'
    (slot.repad (p := 2) (by norm_num) r.wheel.starts)
  intro z l₁ l₂ opens k
  have narrow : q.passage b u u' (Ω ⊓ k) :=
    ⟨hp.1, fun _ hf => hp.2 _ (closure_mono (show Ω ⊓ k ≤ Ω from inf_le_left) hf)⟩
  exact fire w (h := q.j) ⟨_,pos,le_rfl⟩ z _ _ _ k l₁ l₂ (opens _) (opens _)
    (s.arc stop.nn stop'.nn narrow)

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
