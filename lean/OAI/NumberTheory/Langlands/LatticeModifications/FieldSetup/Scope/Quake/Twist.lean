module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.Speeds
import OAI.NumberTheory.Langlands.LatticeModifications.Mist

/-!
# Turning native speeds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace FieldSetup.Scope.Quake
variable {q r : l.Quake} {s t : Bool} {i : S.Leg}
  {w d : S.clock.Panel → ℝ}

open Tags.String

abbrev Race (q : l.Quake) (s : Bool) := S.clock.Native p (q.shape.order s)

private lemma prime_one (p : Nat.Primes) : (1:ℝ) < p := by
  exact_mod_cast p.prop.one_lt

private lemma extend {p} {x : ℝ} (hx : 0 < x) : x < (p : Nat.Primes) * x :=
  (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right (prime_one _) hx)

private structure Lap (p : Nat.Primes) (i : S.Leg) (w d : S.clock.Panel → ℝ) : Prop where
  first : d (.inl i) = p * w (.inl i)
  other : ∀ j, j ≠ .inl i → d j = w j

private lemma Lap.race (g : Rotate i q s r t) (l : Lap p i w d) :
    q.Race s w ↔ r.Race t d := by
  obtain ⟨m, ha, hb⟩ := g.shape.order
  have hnm : i ∉ m := by
    have := r.shape.nodup t
    rw [hb, List.nodup_cons] at this
    exact this.1
  have hp : (0:ℝ) < p := zero_lt_one.trans (prime_one _)
  have hm {j} (ne : j ≠ i) : j ∈ m := by
    have := r.shape.mem t j
    rwa [hb, List.mem_cons, or_iff_right ne] at this
  have eq {j} (ne : j ≠ i) : d (.inl j) = w (.inl j) :=
    l.other _ (fun h => ne (Sum.inl.inj h))
  have same {j} (hj : j ∈ m) : d (.inl j) = w (.inl j) :=
    eq (ne_of_mem_of_not_mem hj hnm)
  constructor
  · intro h
    have pw := h.pairwise
    rw [ha, List.pairwise_append] at pw
    have pos j : 0 < d j := by
      rcases eq_or_ne j (.inl i) with rfl | ne
      · rw [l.first]
        exact mul_pos hp (h.pos _)
      · rw [l.other j ne]
        exact h.pos _
    have lower j : w (.inl j) ≤ d (.inl j) := by
      rcases eq_or_ne j i with rfl | ne
      · rw [l.first]; exact (extend (h.pos _)).le
      · exact (eq ne).symm.le
    refine ⟨pos, ?_, ?_⟩
    · rw [hb, List.pairwise_cons]
      constructor
      · intro j hj
        rw [l.first, same hj]
        exact h.ratio _ _
      · refine pw.1.imp_of_mem ?_
        intro a b a₁ a₂
        rw [same a₁, same a₂]; exact id
    · intro j k
      rcases eq_or_ne k i with rfl | ne
      · rcases eq_or_ne j k with rfl | ne
        · exact extend (pos _)
        · rw [l.first, eq ne]
          exact mul_lt_mul_of_pos_left (pw.2.2 j (hm ne) k (by simp)) hp
      · rw [eq ne]
        exact (h.ratio _ _).trans_le (mul_le_mul_of_nonneg_left (lower j) hp.le)
  · intro h
    have pw := h.pairwise
    rw [hb, List.pairwise_cons] at pw
    have pos j : 0 < w j := by
      have := h.pos j
      rcases eq_or_ne j (.inl i) with rfl | ne
      · rwa [l.first, mul_pos_iff_of_pos_left hp] at this
      · rwa [l.other j ne] at this
    have lower j : w (.inl j) ≤ d (.inl j) := by
      rcases eq_or_ne j i with rfl | ne
      · rw [l.first]; exact (extend (pos _)).le
      · exact (eq ne).symm.le
    refine ⟨pos, ?_, ?_⟩
    · rw [ha, List.pairwise_append]
      refine ⟨pw.2.imp_of_mem ?_, by simp, ?_⟩
      · intro a b a₁ a₂
        rw [same a₁, same a₂]; exact id
      · intro j hj k hk
        obtain rfl := List.mem_singleton.mp hk
        have := h.ratio j k
        rwa [l.first, same hj, mul_lt_mul_iff_right₀ hp] at this
    · intro j k
      rcases eq_or_ne j i with rfl | ne
      · rcases eq_or_ne k j with rfl | ne
        · exact extend (pos _)
        · rw [← l.first, ← eq ne]
          exact pw.1 k (hm ne)
      · rw [← eq ne]
        exact (lower k).trans_lt (h.ratio _ _)

abbrev speed (q : l.Quake) (s) := (q.arr s).boxSpeed p

local notation "I" => Tags.depth p (Tilt p (Cp p))

abbrev Seal (w : S.clock.Panel → ℝ) (D : ℝ) (x y : q.String s) :=
  Tags.String.Contact I (q.speed s w) D x y

private lemma frame (q : l.Quake) (s) (w : S.clock.Panel → ℝ) :
    ((Fin.last _ : (q.profile s).Vertex) = 0 ∧ q.speed s w (.inl 0) = 1) ∨
    ∃ i : (q.profile s).Leg, Fin.last _ = i.succ ∧
      q.speed s w (.inl 0) = p * w (.inl ((q.arr s).legEquiv i)) :=
  Profile.boxWeight_frame (q.profile s) p (w ∘ (q.arr s).panelEquiv)

variable {D : ℝ}

private lemma seal_iff (i : S.Leg) {x y : q.String s} :
    Seal w D x y ↔
      (∀ j, Coset.Close (I (w (.inl j)*D)) (outlet x j) (outlet y j)) ∧
      (∀ j, Coset.Close (I (w (.inr j)*D)) (x.aux j) (y.aux j)) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, h.aux⟩
    obtain ⟨k, rfl⟩ := (q.arr s).legEquiv.surjective j
    rw [outlet, outlet, Equiv.symm_apply_apply]
    exact h.lat k.succ
  · rintro ⟨lat, aux⟩
    have hp (k : (q.profile s).Leg) :
        Coset.Close (I (w (.inl ((q.arr s).legEquiv k))*D)) (x.lat k.succ) (y.lat k.succ) := by
      specialize lat ((q.arr s).legEquiv k)
      rwa [outlet, outlet, Equiv.symm_apply_apply] at lat
    refine ⟨?_, aux⟩
    refine Fin.cases ?_ hp
    rcases frame q s w with ⟨e,_⟩ | ⟨k, e, a⟩
    · have := ((q.arr s).legEquiv.symm i).isLt
      have e₀ : (q.arr s).profile.word.length = 0 := congr_arg Fin.val e
      exact absurd (Nat.zero_lt_of_lt this) (by simp [e₀])
    rw [a, mul_assoc, x.start, y.start, twist_close, e]
    exact hp _

private lemma Lap.seal (g : Rotate i q s r t) (l : Lap p i w d) (x y) :
    Seal d D (g.equiv x) (g.equiv y) ↔ Seal w D x y := by
  rw [seal_iff i, seal_iff i]
  have a := g.rolls_equiv x
  have b := g.rolls_equiv y
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rcases eq_or_ne j i with rfl | ne
    · rw [a.post_i, b.post_i, l.first, mul_assoc, twist_close]
    · rw [a.post_leg _ ne, b.post_leg _ ne, l.other _ (fun h => ne (Sum.inl.inj h))]
  · erw [a.aux, b.aux, l.other _ (by simp)]
    rfl

private lemma sameSealAux (e : q = r) {x y : q.String false} {u v : r.String false}
    (a : Ident x u) (b : Ident y v) : Seal w D u v ↔ Seal w D x y := by
  subst r
  rw [a.eq, b.eq]

private lemma Same.seal (g : Same q s r t) (x y) :
    Seal w D (g.equiv x) (g.equiv y) ↔ Seal w D x y :=
  sameSealAux (x := x) (y := y) (u := g.equiv x) (v := g.equiv y)
    g.solo_eq ⟨(g.ident_equiv x).lat, (g.ident_equiv x).aux⟩
    ⟨(g.ident_equiv y).lat, (g.ident_equiv y).aux⟩

variable {f : q.String s ≃ r.String t} {n : ℕ}

/-- Native panel speeds transport through a spin, as does contact.
Loss in minimum speed is at most the residue prime to the spin length. -/
lemma Spin.speed (h : Spin n f) (hw : q.Race s w) :
    ∃ d, r.Race t d ∧ (∀ j, w j ≤ (p:ℝ)^n * d j) ∧
      ∀ D x y, Seal d D (f x) (f y) ↔ Seal w D x y := by
  classical
  have hp := zero_lt_one.trans (prime_one p)
  induction h generalizing w with
  | nil => exact ⟨w, hw, fun _ => by simp, fun _ _ _ => Iff.rfl⟩
  | same g =>
    refine ⟨w, ?_, fun j => ?_, fun _ x y => g.seal x y⟩
    · unfold Race
      rwa [← g.order]
    · rw [pow_one]; exact (extend (hw.pos _)).le
  | @forward i q s r t g =>
    let d := Function.update w (.inl i) (p * w (.inl i))
    have l : Lap p i w d := ⟨Function.update_self .., fun _ ne => Function.update_of_ne ne ..⟩
    have hd := (l.race g).mp hw
    refine ⟨d, hd, fun j => ?_, fun _ => l.seal g⟩
    rw [pow_one]
    refine le_trans ?_ (extend (hd.pos j)).le
    rcases eq_or_ne j (.inl i) with rfl | ne
    · rw [l.first]
      exact (extend (hw.pos _)).le
    · exact (l.other j ne).symm.le
  | @backward i q s r t g =>
    let d := Function.update w (.inl i) (w (.inl i) / p)
    have l : Lap p i d w :=
      ⟨by simp [d, mul_div_cancel₀ _ hp.ne'], fun _ ne => (Function.update_of_ne ne ..).symm⟩
    refine ⟨d, (l.race g).mpr hw, fun j => ?_, ?_⟩
    · rw [pow_one]
      rcases eq_or_ne j (.inl i) with rfl | ne
      · exact l.first.le
      · rw [← l.other j ne]; exact (extend (hw.pos _)).le
    · intro D x y
      rw [← l.seal g, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  | trans _ _ ih more =>
    obtain ⟨d, hd, low, eq⟩ := ih hw
    obtain ⟨e, he, low', eq'⟩ := more hd
    refine ⟨e, he, fun j => (low j).trans ?_, fun _ _ _ => (eq' ..).trans (eq ..)⟩
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (low' _) (pow_nonneg hp.le _)

lemma speed_lower (q : l.Quake) (s) {m : ℝ} (h : m ≤ 1) (pos : 0 < m)
    (low : ∀ j, m ≤ w j) : ∀ j, m ≤ q.speed s w j := by
  rintro (j|j)
  · refine Fin.cases ?_ (fun _ => low _) j
    rcases frame q s w with ⟨-,e⟩ | ⟨_, -, e⟩
    · exact h.trans_eq e.symm
    · rw [e]
      exact (low _).trans (extend (pos.trans_le (low _))).le
  · exact low _

lemma Spin.synch (h : Spin n f) {x y} (pos : 0 < D)
    (g : Synch ((p:ℝ)^n * D) x y) : Synch D (f x) (f y) := by
  induction h generalizing D with
  | nil => simpa using g
  | same i =>
    rw [pow_one] at g
    exact i.synch (g.mono (extend pos).le)
  | forward i =>
    rw [pow_one] at g
    exact i.synch pos.le (g.mono (extend pos).le)
  | backward i =>
    rw [pow_one] at g
    exact i.synch_symm pos.le g
  | trans _ _ ih more =>
    rw [pow_add, mul_assoc] at g
    exact more pos (ih (mul_pos (pow_pos (zero_lt_one.trans (prime_one _)) _) pos) g)

end FieldSetup.Scope.Quake
end OAI.NumberTheory.Langlands.LatticeModifications
