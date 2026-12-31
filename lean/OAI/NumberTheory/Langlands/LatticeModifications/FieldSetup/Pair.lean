module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

/-!
# Transport of paired poses if the exchanged legs are frozen
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace QuakeShape

/-- The two words are obtained by permuting blocks of frozen legs. -/
def Concord (a : S.QuakeShape) (s : Set S.Leg) : Prop :=
  ∀ k (hk : k < (a.order false).length) (hk' : k < (a.order true).length),
    ((a.order false)[k] ∈ s ∧ (a.order true)[k] ∈ s) ∨
    ((a.order false)[k] = (a.order true)[k] ∧
      ((a.order false).take k).Perm ((a.order true).take k))

lemma Ordinary.concord {a : S.QuakeShape} (h : a.Ordinary) (s : Set S.Leg) :
    a.Concord s := by
  unfold Concord
  rw [h]
  exact fun _ _ _ => Or.inr ⟨rfl, .refl _⟩

lemma Adjacent.concord {a : S.QuakeShape} {i j : S.Leg} (h : a.Adjacent i j)
    {s : Set S.Leg} (hi : i ∈ s) (hj : j ∈ s) :
    a.Concord s := by
  obtain ⟨l, r, h₁, h₂⟩ := h
  unfold Concord
  rw [h₁, h₂]
  clear h₁ h₂
  induction l with
  | nil =>
    simp only [List.nil_append]
    rintro (_|_|k) h h'
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inl ⟨hj, hi⟩
    · exact Or.inr ⟨rfl, .swap ..⟩
  | cons b l ih =>
    simp only [List.cons_append]
    rintro (_|k) h h'
    · exact Or.inr ⟨rfl, .refl _⟩
    · rcases ih k (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h') with e | ⟨e, g⟩
      · exact Or.inl e
      · exact Or.inr ⟨e, g.cons _⟩

variable (a : S.QuakeShape)

private lemma perm : (a.order false).Perm (a.order true) :=
  (List.perm_ext_iff_of_nodup (a.nodup _) (a.nodup _)).mpr
    (fun _ => iff_of_true (a.mem ..) (a.mem ..))

lemma len_lr : (a.profile false).word.length = (a.profile true).word.length :=
  (a.arr false).length_profile.trans <|
    a.perm.length_eq.trans (a.arr true).length_profile.symm

/-- Reindex right vertices in the left profile. -/
def toLeft : (a.profile true).Vertex → (a.profile false).Vertex :=
  Fin.cast (congrArg Nat.succ a.len_lr.symm)

lemma val_toLeft (i : (a.profile true).Vertex) : (a.toLeft i).val = i.val := rfl

private lemma vertex_le {b : Bool} (i : (a.profile b).Vertex) :
    i.val ≤ (a.order b).length :=
  (Nat.le_of_lt_succ i.isLt).trans (a.arr b).length_profile.le

private lemma toLeft_eq {i : (a.profile false).Vertex} {j : (a.profile true).Vertex}
    (h : ((a.order false).take i.val).Perm ((a.order true).take j.val)) :
    i = a.toLeft j := by
  have e := h.length_eq
  rw [List.length_take, List.length_take, min_eq_left (a.vertex_le i),
      min_eq_left (a.vertex_le j)] at e
  exact Fin.ext e

private lemma perm_end :
    ((a.order false).take (a.profile false).word.length).Perm
      ((a.order true).take (a.profile true).word.length) := by
  change (List.take (a.arr false).profile.word.length (a.arr false).order).Perm
    (List.take (a.arr true).profile.word.length (a.arr true).order)
  rw [Arrangement.length_profile, Arrangement.length_profile, List.take_length, List.take_length]
  exact a.perm

end QuakeShape

namespace Scope.Quake

variable {p : Nat.Primes} {l : S.Scope p}

private lemma step_named (q : l.Quake) {b : Bool} {L M : Coset S.n S.Emb (AinfC p)
    (Witt.Frame p (Tilt p (Cp p)))} (i : (q.profile b).Leg) :
    ((q.profile b).step (.inl i)).Modifies ((q.tags b).z (.inl i)) L M ↔
    (q.shape.step ((q.arr b).legEquiv i)).Modifies (q.tag (.inl ((q.arr b).legEquiv i))).z L M := by
  have e : (q.profile b).step (.inl i) = q.shape.step ((q.arr b).legEquiv i) :=
    (q.arr b).word_get i
  rw [e]
  rfl

private lemma step_smul {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    (g : Gauge n E R) {s : Step n E} {L M : Coset n E A R} {z : Rˣ}
    (h : s.Modifies z L M) : s.Modifies z (g • L) (g • M) := by
  obtain ⟨w, rfl, rfl⟩ := h
  exact ⟨g * w, rfl, by rw [Coset.smul_mk, mul_assoc]⟩

/-- Pair lifting. Given a deformed left path, extend to a pair if the reordered legs are
frozen (not changed, and the subpath merely left translated). -/
theorem slide {q : l.Quake} (x : q.Pair) {s : Set S.Leg} (h : q.shape.Concord s)
    (t : S.clock.Panel → StringTag p)
    (fixed : ∀ a ∈ s, t (.inl a) = q.tag (.inl a))
    (y : ({ q with tag := t } : l.Quake).String false)
    (g : (q.profile false).Vertex → Gauge S.n S.Emb (Witt.Frame p (Tilt p (Cp p))))
    (hy : ∀ i, y.lat i = g i • (x.string false).lat i)
    (hg : ∀ i : (q.profile false).Leg, ((q.arr false).legEquiv i) ∈ s →
      g i.succ = g i.castSucc) :
    ∃ y' : ({ q with tag := t } : l.Quake).Pair, y'.label = x.label ∧
      y'.string false = y ∧
      ∀ j, (y'.string true).lat j = g (q.shape.toLeft j) • (x.string true).lat j := by
  let q' : l.Quake := { q with tag := t }
  let L (j : (q.profile true).Vertex) := g (q.shape.toLeft j) • (x.string true).lat j

  have sync (i : (q.profile false).Vertex) (j : (q.profile true).Vertex)
      (hp : ((q.shape.order false).take i.val).Perm ((q.shape.order true).take j.val)) :
      y.lat i = L j := by
    rw [hy, x.compat.2 i j hp, q.shape.toLeft_eq hp]
  have start : L 0 = (q'.tags true).twist (L (Fin.last _)) := by
    rw [← sync 0 0 (.refl _), ← sync (Fin.last _) (Fin.last _) q.shape.perm_end]
    exact y.start
  have leg (j : (q.profile true).Leg) :
      ((q.profile true).step (.inl j)).Modifies ((q'.tags true).z (.inl j))
        (L j.castSucc) (L j.succ) := by
    apply (step_named q' (b := true) j).mpr
    change (q.shape.step ((q.arr true).legEquiv j)).Modifies
      (t (.inl ((q.arr true).legEquiv j))).z _ _
    let i : (q.profile false).Leg := Fin.cast q.shape.len_lr.symm j
    have hi : j.val < (q.shape.order false).length := i.isLt.trans_eq (q.arr false).length_profile
    have hj : j.val < (q.shape.order true).length := j.isLt.trans_eq (q.arr true).length_profile
    rcases h j.val hi hj with ⟨hi', hj'⟩ | ⟨e, d⟩
    · rw [fixed ((q.arr true).legEquiv j) hj']
      dsimp only [L]
      rw [show g (q.shape.toLeft j.succ) = g (q.shape.toLeft j.castSucc) from hg i hi']
      apply step_smul
      exact (step_named q (b := true) j).mp ((x.string true).leg j)
    · have d' : ((q.shape.order false).take (j.val + 1)).Perm
          ((q.shape.order true).take (j.val + 1)) := by
        rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hj, e]
        exact d.append_right _
      have e' : (q.arr false).legEquiv i = (q.arr true).legEquiv j := e
      rw [← e', ← sync i.castSucc j.castSucc d, ← sync i.succ j.succ d']
      exact (step_named q' (b := false) i).mp (y.leg i)

  let z : q'.String true := ⟨L, y.aux, start, leg, y.auxMod⟩
  let str : (b : Bool) → q'.String b
    | false => y
    | true => z
  exact ⟨⟨str, x.label, (fun _ => rfl), sync⟩, rfl, rfl, fun _ => rfl⟩

end Scope.Quake

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
