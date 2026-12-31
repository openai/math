module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Transversal
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic

/-!
# Catalyst coordinates

A catalyst is a realized quotient K/H. Here we give transversals and chart
criteria. To verify that a gate serves as a chart one can check two
identities on unrestricted points of K (rather than representatives).

There are two useful coordinatizations when H ≤ K ≤ L and we read a smaller
quotient in L/H:

* split off a copy of K/H; the other letter enumerates L/K;
* read L/K and file the remaining K/H.

For both, use transversals and `Models.encode`: encode any transversal as catalyst
values.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {ι B : Type} [AddCommGroup B]
  {H K : ML ι B} {D : ALab finiteKit} {J : Mark ι B D}
  {a : Catalyst ι B}

namespace Catalyst

def Valid.hom (h : a.Valid K) : K →+ a.C :=
  AddMonoidHom.mk' (fun x => a.q x) fun x y => h.add _ x.property _ y.property

lemma Valid.zero (h : a.Valid K) : a.q 0 = 0 := map_zero h.hom

lemma Valid.sub (h : a.Valid K) {x y} (hx : x ∈ K) (hy : y ∈ K) :
    a.q (x-y) = a.q x - a.q y :=
  map_sub h.hom ⟨x,hx⟩ ⟨y,hy⟩

def Valid.rep (h : a.Valid K) (c : a.C) : G ι B := (h.surj c).choose

lemma Valid.rep_mem (h : a.Valid K) (c : a.C) : h.rep c ∈ K :=
  (h.surj c).choose_spec.1

@[simp] lemma Valid.q_rep (h : a.Valid K) (c : a.C) : a.q (h.rep c) = c :=
  (h.surj c).choose_spec.2

/-- Model K/H. -/
structure Models (a : Catalyst ι B) (H K : ML ι B) : Prop extends a.Valid K where
  le : H ≤ K
  zero_iff : ∀ {x}, x ∈ K → (a.q x = 0 ↔ x ∈ H)

lemma Valid.exists_models (h : a.Valid K) : ∃ H, a.Models H K := by
  refine ⟨h.hom.ker.map K.subtype, h, ?_, ?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · intro x hx
    exact ⟨fun he => ⟨⟨x,hx⟩,he,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact hy⟩

lemma Models.eq (h : a.Models H K) {x y} (hx : x ∈ K) (hy : y ∈ K) :
    a.q x = a.q y ↔ Cong H x y := by
  rw [Cong.iff, ← h.zero_iff (K.sub_mem hx hy), h.sub hx hy, sub_eq_zero]

lemma Models.covers (h : a.Models H K) (hle : H ≤ J.J0) (hk : J.J ≤ K) :
    a.Covers K J :=
  ⟨h.toValid, hk, fun _ hx he => hle ((h.zero_iff hx).mp he)⟩

lemma Models.le_period (h : a.Models H K) (hc : a.Covers K J) :
    H ≤ J.J0 :=
  fun _ hx => hc.ker _ (h.le hx) ((h.zero_iff (h.le hx)).mpr hx)

lemma Models.rep_q (h : a.Models H K) {x} (hx : x ∈ K) :
    Cong H (h.rep (a.q x)) x :=
  (h.eq (h.rep_mem _) hx).mp (h.q_rep _)

lemma Models.transversal (h : a.Models H K) : Transversal H K h.rep where
  le := h.le
  mem := h.rep_mem
  inj he := by simpa using (h.eq (h.rep_mem _) (h.rep_mem _)).mpr he
  cover _ hx := ⟨_, h.rep_q hx⟩

lemma Models.card (h : a.Models H K) : Nat.card a.C = H.relIndex K := h.transversal.card

lemma Models.pos (h : a.Models H K) : 0 < H.relIndex K :=
  h.card ▸ Nat.card_pos

def Models.encode (h : a.Models H K) {X : Lab finiteKit} {r : X → G ι B}
    (hr : Transversal H K r) : X.Gate a.C.lab :=
  ⟨hr.equiv h.transversal, True.intro⟩

lemma Models.encode_apply (h : a.Models H K) {X : Lab finiteKit} {r : X → G ι B}
    (hr : Transversal H K r) (x : X) :
    h.encode hr x = a.q (r x) :=
  (h.q_rep _).symm.trans ((h.eq (h.rep_mem _) (hr.mem _)).mpr
    (hr.equiv_spec h.transversal x))

lemma exists_models (hle : H ≤ K) (h : 0 < H.relIndex K) :
    ∃ a : Catalyst ι B, a.Models H K := by
  classical
  have : Finite (Classes H K) := (Nat.card_pos_iff.mp h).2
  refine ⟨⟨.ofFinite (Classes H K), fun x => if hx : x ∈ K then ((⟨x,hx⟩ : K) : Classes H K) else 0⟩,
    ⟨?_, ?_⟩, hle, ?_⟩
  · intro x hx y hy
    simp only [dite_true, hx, hy, K.add_mem hx hy]
    rfl

  · intro (c : Classes H K)
    exact ⟨_, c.out.property, (dite_eq_left c.out.property).trans (QuotientAddGroup.out_eq' _)⟩
  · intro x hx
    simp only [dite_eq_left hx]
    exact QuotientAddGroup.eq_zero_iff _

lemma Covers.mono (hc : a.Covers K J) {D' : ALab finiteKit} {J' : Mark ι B D'}
    (hj : J'.J ≤ J.J) (hp : J.J0 ≤ J'.J0) :
    a.Covers K J' :=
  ⟨hc.toValid, hj.trans hc.le, fun x hx he => hp (hc.ker x hx he)⟩

end Catalyst

lemma Mark.Valid.models (h : J.Valid) : J.catalyst.Models J.J0 J.J where
  add x hx y hy := by
    rw [catalyst_q _ _ (J.J.add_mem hx hy), catalyst_q _ _ hx, catalyst_q _ _ hy]
    exact map_add J.digit ⟨x,hx⟩ ⟨y,hy⟩
  surj d := by
    obtain ⟨x,hx⟩ := h.surj d
    exact ⟨x.val, x.property, (catalyst_q _ _ _).trans hx⟩
  le := J.J0_le
  zero_iff hx := by rw [catalyst_q _ _ hx]; exact (mk_mem_J0 hx).symm

namespace Catalyst

variable {R P : Lab finiteKit}
  {e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))}

lemma IsChart.digit_q (he : a.IsChart J e) (hc : a.Covers K J) {x} (hx : x ∈ K) (j : J.J) :
    (e (a.q (x + j))).2.1 = (e (a.q x)).2.1 + J.digit j := by
  rw [hc.add x hx _ (hc.le j.property)]
  exact he.digit _ _

lemma IsChart.residue_q (he : a.IsChart J e) (hc : a.Covers K J) {x y}
    (hx : x ∈ K) (hy : y ∈ K) :
    (e (a.q x)).1 = (e (a.q y)).1 ↔ Cong J.J x y := by
  rw [he.residue]
  constructor
  · rintro ⟨j,hj,he⟩
    obtain ⟨H,h⟩ := hc.exists_models
    rw [← hc.add y hy _ (hc.le hj), h.eq hx (K.add_mem hy (hc.le hj))] at he
    refine (he.mono ((h.le_period hc).trans J.J0_le)).trans ?_
    rw [Cong, map_add, Cong.cl_zero hj, add_zero]
  · intro h
    exact ⟨x-y,h.mem,by rw [hc.sub hx hy]; abel⟩

lemma isChart_of (hc : a.Covers K J)
    (res : ∀ {x y}, x ∈ K → y ∈ K →
      ((e (a.q x)).1 = (e (a.q y)).1 ↔ Cong J.J x y))
    (dig : ∀ {x}, x ∈ K → ∀ (j : J.J),
      (e (a.q (x + j))).2.1 = (e (a.q x)).2.1 + J.digit j) :
    a.IsChart J e where
  residue c c' := by
    constructor
    · obtain ⟨x,hx,rfl⟩ := hc.surj c
      obtain ⟨y,hy,rfl⟩ := hc.surj c'
      exact fun h => ⟨x-y, ((res hx hy).mp h).mem, by rw [hc.sub hx hy]; abel⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨x,hx,rfl⟩ := hc.surj c'
      rw [← hc.add x hx _ (hc.le hj), res (K.add_mem hx (hc.le hj)) hx,
        Cong, map_add, Cong.cl_zero hj, add_zero]
  digit c j := by
    obtain ⟨x,hx,rfl⟩ := hc.surj c
    rw [← hc.add x hx _ (hc.le j.property), dig hx]

lemma IsChart.card (he : a.IsChart J e) (hc : a.Covers K J) :
    Nat.card R = J.J.relIndex K := by
  obtain ⟨d⟩ := (inferInstance : Nonempty D)
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  let r (x : R) := hc.toValid.rep (e.symm (x,d,p))
  have hr (x) : r x ∈ K := hc.rep_mem _
  have eq (x) : (e (a.q (r x))).1 = x := by simp [r]

  refine Transversal.card (r := r) ⟨hc.le,hr,fun h => ?_,fun x hx => ⟨(e (a.q x)).1, ?_⟩⟩
  · simpa only [eq] using (he.residue_q hc (hr _) (hr _)).mpr h
  · exact (he.residue_q hc (hr _) hx).mp (eq (e (a.q x)).1)

lemma isChart_of_render (hc : a.Covers K J) (hv : J.Valid)
    {r : R → G ι B} (hr : Transversal J.J K r)
    (showing : ∀ x ∈ K,
      let z := e (a.q x)
      Cong J.J0 x (hv.models.rep z.2.1 + r z.1)) :
    a.IsChart J e := by
  let z x := e (a.q x)
  have hs {x} (hx : x ∈ K) : Cong J.J x (r (z x).1) :=
    ((showing x hx).mono J.J0_le).trans (by
      erw [Cong, map_add, Cong.cl_zero (hv.models.rep_mem _), zero_add])
  have res {x y} (hx : x ∈ K) (hy : y ∈ K) :
      (z x).1 = (z y).1 ↔ Cong J.J x y :=
    ⟨fun he => (hs hx).trans (by rw [he]; exact (hs hy).symm),
      fun he => hr.inj (((hs hx).symm.trans he).trans (hs hy))⟩
  refine isChart_of hc res ?_
  intro x hx j
  let y := x + j.val
  have hy := K.add_mem hx (hc.le j.property)
  have hrxy : (z y).1 = (z x).1 :=
    (res hy hx).mpr (by rw [Cong.iff, add_sub_cancel_left]; exact j.property)
  have he : Cong J.J0 (hv.models.rep (z y).2.1)
      (hv.models.rep (z x).2.1 + j.val) := by
    have h₁ := (showing y hy).eq
    change cl _ y = cl _ (_ + r (z y).1) at h₁
    rw [hrxy, map_add, map_add] at h₁
    rw [Cong, eq_sub_iff_add_eq.mpr h₁.symm]
    rw [map_add, (showing x hx).eq, map_add]
    abel
  have := (hv.models.eq (hv.models.rep_mem _)
    (J.J.add_mem (hv.models.rep_mem _) j.property)).mpr he
  erw [hv.models.add _ (hv.models.rep_mem _) _ j.property, hv.models.q_rep, hv.models.q_rep,
    J.catalyst_q _ j.property] at this
  exact this

lemma Models.chart (h : a.Models H K) (hv : J.Valid)
    {r : R → G ι B} (hr : Transversal J.J K r)
    {p : P → G ι B} (hp : Transversal H J.J0 p) :
    ∃ e : Lab.Gate a.C.lab (R.prod (D.lab.prod P)), a.IsChart J e ∧
      ∀ s d t, e.symm (s,d,t) = a.q (p t + (hv.models.rep d + r s)) := by
  let f : R.prod (D.lab.prod P) → G ι B := fun x => p x.2.2 + (hv.models.rep x.2.1 + r x.1)
  have hf : Transversal H K f :=
    (hp.prod (hv.models.transversal.prod hr)).comp (Y := R.prod (D.lab.prod P))
      ⟨fun x => (x.2.2, x.2.1, x.1), fun x => (x.2.2, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩
  let e := (h.encode hf).symm
  refine ⟨e,isChart_of_render (h.covers hp.le hr.le) hv hr ?_,fun _ _ _ => h.encode_apply hf _⟩
  intro x hx z
  have he : a.q x = a.q (f z) :=
    (e.symm_apply_apply _).symm.trans (h.encode_apply hf z)
  refine (((h.eq hx (hf.mem z)).mp he).mono hp.le).trans ?_
  unfold f
  rw [Cong.iff, add_sub_cancel_right]
  exact hp.mem _

lemma Models.sub_index (h : a.Models H K) {S T : ML ι B}
    (h₀ : H ≤ S) (h₁ : S ≤ T) (h₂ : T ≤ K) :
    0 < S.relIndex T := by
  by_contra! hle
  have hz := h.pos.ne'
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h₀ (h₁.trans h₂),
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ h₁ h₂, Nat.eq_zero_of_le_zero hle,
    zero_mul, mul_zero] at hz
  exact hz rfl

lemma Models.sub_trans (h : a.Models H K) {S T : ML ι B}
    (h₀ : H ≤ S) (h₁ : S ≤ T) (h₂ : T ≤ K) :
    ∃ (X : Lab finiteKit) (r : X → G ι B), Transversal S T r :=
  have : Finite (Classes S T) := (Nat.card_pos_iff.mp (h.sub_index h₀ h₁ h₂)).2
  ⟨.ofFinite (Classes S T), _, Classes.transversal h₁⟩

lemma Covers.exists_chart (hc : a.Covers K J) (hv : J.Valid) :
    ∃ (R P : Lab finiteKit) (e : Lab.Gate a.C.lab (R.prod (D.lab.prod P))),
      a.IsChart J e := by
  obtain ⟨H,h⟩ := hc.exists_models
  have hp := h.le_period hc
  obtain ⟨R,r,hr⟩ := h.sub_trans (hp.trans J.J0_le) hc.le le_rfl
  obtain ⟨P,p,ht⟩ := h.sub_trans le_rfl hp (J.J0_le.trans hc.le)
  obtain ⟨e,he,_⟩ := h.chart hv hr ht
  exact ⟨R,P,e,he⟩

end Catalyst
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
