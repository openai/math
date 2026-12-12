module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Move
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Derivative

/-!
# Lifting derivations through moves

If `e` is exceptional, the multiple `e δ` of each derivation lifts.
This gives the two inclusions needed for the coefficient-ideal step:

* transforming derivatives gives part of the derivative ideal
  for the transformed problem;
* differential containments between adjacent coefficient levels
  persist in lifted directions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P Q : Place k} {H C I J K : Ideal P.A}
  {δ : P.Diff} {δ' : Q.Diff}

structure DiffIn (δ : P.Diff) (I J : Ideal P.A) : Prop where
  le : I ≤ J
  send : ∀ ⦃a⦄, a ∈ I → δ a ∈ J

lemma Logs.diffIn (h : Logs δ I) : DiffIn δ I I := ⟨le_rfl, h⟩

namespace DiffIn

lemma mono (h : DiffIn δ I J) (hj : J ≤ K) : DiffIn δ I K :=
  ⟨h.le.trans hj, fun _ hx => hj (h.send hx)⟩

lemma sup (h : DiffIn δ I K) (h' : DiffIn δ J K) : DiffIn δ (I ⊔ J) K := by
  refine ⟨sup_le h.le h'.le, fun x hx => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact K.add_mem (h.send ha) (h'.send hb)

lemma add (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H ⊔ I) (H ⊔ J) :=
  (hl.diffIn.mono le_sup_left).sup (h.mono le_sup_right)


lemma quotBy (h : DiffIn δ I J) (hl : Logs δ H) :
    DiffIn δ (I.quotBy H) (J.quotBy H) := by
  refine ⟨Ideal.quotBy_mono h.le le_rfl, fun x hx => Ideal.mem_quotBy.mpr fun y hy => ?_⟩
  have ha := Ideal.mem_quotBy.mp hx
  have hb := h.send (ha y hy)
  rw [δ.mul, J.add_mem_iff_right (h.le (ha _ (hl hy)))] at hb
  rwa [mul_comm]

lemma mul (h : DiffIn δ I J) (hl : Logs δ H) : DiffIn δ (H*I) (H*J) := by
  refine ⟨Ideal.mul_mono le_rfl h.le, fun x hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun x => δ x ∈ H*J) hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul, δ.mul, mul_comm b]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha (h.send hb))
      (Ideal.mul_mem_mul (hl ha) (h.le hb))
  · intro x y hx hy
    rw [map_add]; exact Ideal.add_mem _ hx hy

lemma of_map {J' : Ideal Q.A} (φ : P.A →+* Q.A)
    (le : I.map φ ≤ J') (h : ∀ x ∈ I, δ' (φ x) ∈ J') :
    DiffIn δ' (I.map φ) J' := by
  let v := fun x : I => φ x.val
  have eq : I.map φ = gen v := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr fun x hx => mem_gen v ⟨x,hx⟩
    · exact gen_le.mpr fun x => Ideal.mem_map_of_mem _ x.2
  rw [eq] at le ⊢
  exact ⟨le, fun _ => diff_gen le (fun x => h _ x.2)⟩

end DiffIn

lemma Logs.pow (hl : Logs δ H) (n : ℕ) : Logs δ (H^n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun _ _ => trivial
  | succ n ih => rw [pow_succ]; exact (hl.diffIn.mul ih).send

namespace Move

variable (s : Move P Q)

structure Lifts (e : Q.A) (δ : P.Diff) (δ' : Q.Diff) : Prop where
  exceptional : van e = s.E
  eq : ∀ a, δ' (s.φ a) = e * s.φ (δ a)

variable {e : Q.A}

private lemma lifts_of_coords {ι : Type} {z : ι → P.A}
    (he : van e = s.E) (hz : P.Chart z)
    (hd : ∀ i, δ' (s.φ (z i)) = e * s.φ (δ (z i))) :
    s.Lifts e δ δ' := by
  let a : P.scalar.Tangent s.φ :=
    RingHom.Tangent.push (RingHom.id k) s.φ s.scalar rfl δ'
  let b : P.scalar.Tangent s.φ := e • RingHom.Tangent.map s.φ δ
  have eq : a = b := hz.unique hd
  exact ⟨he, DFunLike.congr_fun eq⟩

private lemma lifts_passive (h : s.C = ⊤) (he : van e = s.E) (δ : P.Diff) :
    ∃ δ', s.Lifts e δ δ' := by
  obtain ⟨w, hw⟩ := (P.coord_empty (0 : Empty → P.A)).exists_chart
  let z := Sum.elim (0 : Empty → P.A) w
  obtain ⟨δ', hd⟩ := (s.passive h hw.coord).diff (fun i => e * s.φ (δ (z i)))
  exact ⟨δ', s.lifts_of_coords he hw hd⟩

lemma lift (he : van e = s.E) (δ : P.Diff) : ∃ δ', s.Lifts e δ δ' := by
  by_cases h : s.C = ⊤
  · exact s.lifts_passive h he δ
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, eq⟩ := hc h
  obtain ⟨w, hw⟩ := hz.exists_chart
  obtain ⟨i,v,hv,hi,hi',hj⟩ := s.changeCoord h hw.coord eq
  obtain ⟨q,hq⟩ := mem_van_iff.mp (show e ∈ van (v i) from van_le.mp (he.trans hi.symm).le)
  let a j := if j = i then e * s.φ (δ (z i))
    else q * (s.φ (δ (z j)) - v j * s.φ (δ (z i)))
  obtain ⟨δ', hd⟩ := hv.diff (Sum.elim a (fun j => e * s.φ (δ (w j))))
  refine ⟨δ', s.lifts_of_coords he hw ?_⟩
  rintro (j|j)
  · have di : δ' (v i) = e * s.φ (δ (z i)) :=
      (hd (.inl i)).trans (ite_eq_left rfl)
    change δ' (s.φ (z j)) = e * s.φ (δ (z j))
    by_cases hji : j = i
    · rw [hji, hi']; exact di
    rw [hj j hji, δ'.mul, di, show δ' (v j) = a j from hd (.inl j)]
    dsimp only [a]; rw [ite_eq_right hji, hq]; ring
  · exact hd (.inr j)

variable {s}

lemma Lifts.mem (hd : s.Lifts e δ δ') : e ∈ s.E :=
  van_le.mp hd.exceptional.le

lemma Lifts.logs (hd : s.Lifts e δ δ') : Logs δ' s.E :=
  (DiffIn.of_map (I := s.C) s.φ le_rfl fun x _ => by
    rw [hd.eq]; exact Ideal.mul_mem_right _ _ hd.mem).send

lemma Lifts.logs_strict (hd : s.Lifts e δ δ') (hl : Logs δ H) :
    Logs δ' (s.strict H) := by
  have d : DiffIn δ' (H.map s.φ) (H.map s.φ) :=
    DiffIn.of_map _ le_rfl fun x hx => by
      rw [hd.eq]; exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hl hx))
  exact (d.quotBy hd.logs).send

lemma generator_ne (he : van e = s.E) : e ≠ 0 := fun hz =>
  one_ne_zero (s.cuts_E.cancel_mem (a := 1) he (by rw [hz, zero_mul]; exact rfl))

lemma Lifts.unit (hd : s.Lifts e δ δ') {t : P.A} {t' : Q.A}
    (u : IsUnit (δ t)) (eq : s.φ t = e*t') (ht : ¬ IsUnit t') :
    IsUnit (δ' t') := by
  have hm := hd.logs hd.mem
  rw [← hd.exceptional] at hm
  obtain ⟨q,hq⟩ := mem_van_iff.mp hm
  have ha : s.φ (δ t) = δ' t' + t' * q := by
    apply mul_left_cancel₀ (s.generator_ne hd.exceptional)
    rw [← hd.eq, eq, δ'.mul, hq, mul_add, mul_left_comm t']
  have hb := u.map s.φ
  rw [ha] at hb
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hb).resolve_right
    (fun hw => ht (isUnit_of_mul_isUnit_left hw))

variable (s) {n : ℕ}

/-- Transforming a derivative ideal gives a subideal of
the derivative ideal of the transform. -/
lemma ctrl_D_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C (n+1)) :
    s.ctrl H n (D H I) ≤ D (s.strict H) (s.ctrl H (n+1) I) := by
  let I' := s.ctrl H (n+1) I
  let L := D (s.strict H) I'
  have hlo : s.strict H ≤ L := s.le_ctrl.trans le_D
  have cut := s.cuts_strict h le
  suffices hv : (D H I).map s.φ ≤ s.strict H ⊔ s.E ^ n * L by
    change _ ≤ L
    calc
      _ ≤ (s.strict H ⊔ s.E ^ n * L).quotBy (s.E ^ n) :=
        Ideal.quotBy_mono (sup_le le_sup_left hv) le_rfl
      _ = L := by rw [(cut.pow n).quot_mul, sup_eq_right.mpr hlo]
  obtain ⟨e,he⟩ := s.exists_generator
  have hm : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * I' := (s.carries_ctrl hi).same.le
  rw [Ideal.map_le_iff_le_comap]
  apply D_le
  · rw [← Ideal.map_le_iff_le_comap]
    exact hm.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_D))
  · intro δ hl x hx
    obtain ⟨δ',hd⟩ := s.lift he δ
    have hl' := hd.logs_strict hl
    have df : DiffIn δ' I' L := ⟨le_D, fun _ => hl'.mem_D⟩
    change s.φ (δ x) ∈ s.strict H ⊔ s.E ^ n * L
    apply (cut.mul_mem_iff he).mp
    rw [← hd.eq, ← mul_assoc, ← pow_succ']
    exact ((df.mul (hd.logs.pow _)).add hl').send (hm (Ideal.mem_map_of_mem _ hx))

lemma ctrl_jets_le (h : Neat H) (le : H ≤ s.C) (hi : I ≤ fil H s.C n)
    {r : ℕ} (hr : r ≤ n) :
    s.ctrl H (n-r) (jets H r I) ≤ jets (s.strict H) r (s.ctrl H n I) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [jets_succ, jets_succ]
    have eq : n-(r+1) + 1 = n-r := by omega
    refine (s.ctrl_D_le h le (by rw [eq]; exact jets_le_fil hi r)).trans ?_
    rw [eq]
    exact D_mono (ih (by omega))

/-- The order cannot increase through the marked level.
The nonemptiness condition is about the subspace. -/
lemma order_le (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (ne : s.strict H ≠ ⊤)
    {r : ℕ} (hr : r ≤ n+1)
    (ho : s.ctrl H n I ≤ fil (s.strict H) Q.m r) :
    I ≤ fil H P.m r := by
  cases r with
  | zero => rw [fil_zero]; exact le_top
  | succ r =>
    apply not_not.mp
    rw [← h.jets_maximal (s.proper_of_strict ne)]
    intro he
    rw [((s.neat_strict h le).flag_m ne).detect_order] at ho
    have hn := (s.ctrl_jets_le h le hi (show r ≤ n by omega)).trans ho
    rw [he, s.ctrl_top] at hn
    exact Q.proper (top_unique hn)

lemma order_le_passive (hs : s.C = ⊤) (h : Neat H)
    (ne : H.map s.φ ≠ ⊤) (ho : I.map s.φ ≤ fil (H.map s.φ) Q.m n) :
    I ≤ fil H P.m n := by
  apply s.order_le (n := n) h (by rw [hs]; exact le_top)
    (by rw [hs, fil_top_right]; exact le_top)
    (by rwa [s.strict_passive hs]) (Nat.le_succ _)
  rw [ctrl, s.strict_passive hs, s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Ideal.quotBy_top]
  exact sup_le le_fil ho

lemma order_iff_passive (hs : s.C = ⊤) [IsLocalHom s.φ] (h : Neat H) :
    I.map s.φ ≤ fil (H.map s.φ) Q.m n ↔ I ≤ fil H P.m n := by
  constructor
  · by_cases he : H = ⊤
    · intro; rw [he, fil_top_left]; exact le_top
    exact s.order_le_passive hs h (s.map_proper he)
  · intro hi
    refine (Ideal.map_mono hi).trans ?_
    rw [map_fil]
    exact fil_mono le_rfl (IsLocalRing.map_maximalIdeal_le _)

/-- A contact element transforms to a contact element
(the jets condition). -/
lemma jets_ratio (h : Neat H) (le : H ≤ s.C)
    (hi : I ≤ fil H s.C n) (hn : 0 < n)
    {t : P.A} (ht : t ∈ jets H (n-1) I)
    {t' : Q.A} (he : van e = s.E) (eq : s.φ t = e*t') :
    t' ∈ jets (s.strict H) (n-1) (s.ctrl H n I) := by
  apply s.ctrl_jets_le h le hi (Nat.sub_le _ _)
  rw [show n-(n-1) = 1 by omega, ctrl, pow_one, ← he, mem_quotBy_van, ← eq]
  exact Submodule.mem_sup_right (Ideal.mem_map_of_mem _ ht)

variable {s}

/-- A differential containment for adjacent levels of a coefficient
system is preserved. -/
lemma Lifts.diffIn (hd : s.Lifts e δ δ') (h : Neat H) (le : H ≤ s.C)
    (hl : Logs δ H)
    (hi : I ≤ fil H s.C (n+1)) (hj : J ≤ fil H s.C n)
    (d : DiffIn δ I (I ⊔ J)) :
    DiffIn δ' (s.ctrl H (n+1) I)
      (s.ctrl H (n+1) I ⊔ s.ctrl H n J) := by
  let I' := s.ctrl H (n+1) I
  let J' := s.ctrl H n J
  let K := I' ⊔ J'
  have im : I.map s.φ ≤ s.strict H ⊔ s.E ^ (n+1) * K :=
    (s.carries_ctrl hi).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_left))
  have jm : J.map s.φ ≤ s.strict H ⊔ s.E ^ n * K :=
    (s.carries_ctrl hj).same.le.trans
      (sup_le_sup le_rfl (Ideal.mul_mono le_rfl le_sup_right))
  have lo : s.strict H ≤ K := s.le_ctrl.trans le_sup_left
  suffices d' : DiffIn δ' (I.map s.φ) (s.strict H ⊔ s.E ^ (n+1) * K) by
    have := (((hd.logs_strict hl).diffIn.mono le_sup_left).sup d').quotBy (hd.logs.pow (n+1))
    rw [((s.cuts_strict h le).pow _).quot_mul, sup_eq_right.mpr lo] at this
    exact this
  have hm : (I ⊔ J).map s.φ ≤ s.strict H ⊔ s.E ^ n * K := by
    rw [Ideal.map_sup]
    exact sup_le (im.trans (sup_le_sup le_rfl (Ideal.mul_mono
      (Ideal.pow_le_pow_right (Nat.le_succ _)) le_rfl))) jm
  apply DiffIn.of_map _ im
  intro x hx
  rw [hd.eq, pow_succ', mul_assoc]
  exact ((s.cuts_strict h le).mul_mem_iff hd.exceptional).mpr
    (hm (Ideal.mem_map_of_mem _ (d.send hx)))

end Move

end OAI.NumberTheory.Transcendence.Resolution
