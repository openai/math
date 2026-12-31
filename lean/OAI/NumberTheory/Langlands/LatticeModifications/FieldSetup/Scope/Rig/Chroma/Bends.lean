module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Bar

/-!
# Auxiliary bending: ghost displacements, finite nets, and turns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open MGL Wall Gale TurnPlan
open Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

lemma aux_tag (j) : (a.tags c.z).z (.inr j) = c.β.z := by
  rw [← c.lit.aux j]
  rfl

variable {x y : a.Key → WI p} {t : ℝ}

private lemma upper_eq {n : ℕ} (s : Step n Unit) (f g : s.UpperIdx → WI p)
    (h : ∀ k, c.β.α ∣ g k - f k) :
    Coset.mk (WI p) (Gauge.map (algebraMap (WI p) (WR p)) (s.upper f) * s.diag c.β.z) =
      Coset.mk (WI p) (Gauge.map (algebraMap (WI p) (WR p)) (s.upper g) * s.diag c.β.z) := by
  choose u hu using h
  let ι := algebraMap (WI p) (WR p)
  have eq : Gauge.map ι (s.upper (c.β.α • u)) * s.diag c.β.z =
      s.diag c.β.z * Gauge.map ι (s.upper u) := by
    rw [← Step.across_iff_diag,c.β.z_val,Gauge.matrix_map,Gauge.matrix_map]
    exact (s.across_upper ..).map _
  have eg : g = f + c.β.α • u := funext fun k => sub_eq_iff_eq_add'.mp (hu k)
  rw [eg,s.upper_add,map_mul,mul_assoc,eq, ← mul_assoc,Coset.mk_mul_map]

private lemma aux_run (b : a.Bend) (x : a.Key → WI p) (j) :
    (a.run (a.bent b) (a.paint x)).aux j =
      (a.astep j).upper (fun k => p.val * (b ⟨j,k⟩ : WI p) + x (.inr ⟨j,k⟩)) := by
  erw [run_aux,capo,bent,Step.map_upper, ← Step.upper_add]
  congr 1
  funext k
  rw [Pi.add_apply,map_mul,map_natCast]
  rfl

private lemma same (hx : a.Soft x) {b d : a.Bend}
    (main : ∀ j, x (.inl j) = y (.inl j))
    (aux : ∀ k, c.β.α ∣ p.val * (d k : WI p) + y (.inr k) -
                            (p.val * (b k : WI p) + x (.inr k))) :
    a.color c.z b x = a.color c.z d y := by
  have h := hx.paint.isSeed c.z (a.bent b)
  have leq (B i v) :
      (a.run (a.bent b) (a.paint x)).line (a.tags c.z) B i v =
        (a.run (a.bent d) (a.paint y)).line (a.tags c.z) B i v := by
    have : (fun k => x (.inl ⟨i,k⟩)) = (fun k => y (.inl ⟨i,k⟩)) :=
      funext fun k => main _
    simp only [Dress.line,run_P,paint,leg_tinct,this]
  symm
  apply IsSeed.seed_eq
  exact {
    vic := h.vic
    eqn := fun i => by rw [← leq]; exact h.eqn i
    lat := fun hv => by rw [← leq]; exact h.lat hv
    aux := fun j => (h.toPlays.aux j).trans (by
      rw [Dress.extra,Dress.extra,aux_tag,aux_run,aux_run]
      exact c.upper_eq _ _ _ (fun _ => aux _))
  }

lemma ghost_aux (j : a.Reed) (ht : 0 < t) {u} (hu : u ∈ safe p t) (n : ℤ)
    (hd : c.β.α ∣ u + p.val * (n : WI p)) :
    c.Ghost t (.inr j) u := by
  refine ⟨hu,?_⟩
  intro r hr b
  let d : a.Bend := fun k => b k + if k = j then n else 0
  refine ⟨d,1,one_mem _,?_⟩
  have eq : a.color c.z b (spot (.inr j) r) = a.color c.z d (spot (.inr j) (r+u)) := by
    apply c.same (soft_spot _ (safe_pos p ht) hr) (by simp [spot])
    intro k
    by_cases e : k = j
    · subst k
      simp only [spot,d,ite_true,Int.cast_add]
      convert hd using 1
      ring
    · simp [spot,d,e]
  rw [Quake.shift_one,eq]
  exact .refl _

lemma pure_aux (j : a.Reed) (ht : 0 < t) : c.Pure t (.inr j) := by
  intro x hx
  change c.Ghost _ _ (c.β.α ^ 1 * x)
  rw [pow_one]
  exact c.ghost_aux j ht (Ideal.mul_mem_left _ _ hx) 0 (by simp)

lemma dvd_tone (m : ℕ) : c.β.α ∣ c.tone ^ m - (p.val : WI p)^m :=
  dvd_sub_comm.mpr ((c.βeq.symm ▸ sub_dvd_pow_sub_pow (p.val : WI p) c.tone m))

lemma hit_aux (j : a.Reed) (ht : 0 < t) {m : ℕ} (hm : 0 < m)
    (eq : t = 2 * (m * interval p)) (k) : c.Hit t (.inr j) k := by
  have ek : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  have scale : keyStart (.inr j) k * t = m * interval p := by
    change 1/2 * t = _
    rw [eq]; ring
  have ghost := c.ghost_aux j ht
    (Tags.integralDepth_antitone ((onset_lower c ht.le _ _).trans scale.le) (c.tone_bound m))
    (- (p.val : ℤ)^(m-1)) (by
      push_cast
      rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hm,← sub_eq_add_neg]
      exact c.dvd_tone m)
  exact ⟨_,scale,_,ghost,by rw [ek,pow_zero,one_mul,sub_self]; exact zero_mem _⟩

lemma bent_synch (b d : a.Bend) {m : ℕ} (h : ∀ k, (p.val : ℤ)^m ∣ d k - b k) :
    Synch ((m+1) * interval p) (a.cm (a.bent b) c.z) (a.cm (a.bent d) c.z) := by
  choose n hn using h
  let y : a.Key → WI p := Sum.elim (fun _ => 0) fun k => -(c.tone^(m+1) * (n k : WI p))
  have hy : a.color c.z b 0 = a.color c.z d y := by
    apply c.same (y:=y) a.soft_zero (fun _ => rfl)
    intro k
    let q : WI p := p.val
    have dk : (d k : WI p) = q^m * (n k : WI p) + (b k : WI p) := by
      rw [sub_eq_iff_eq_add.mp (hn k)]
      push_cast; rfl
    change c.β.α ∣ q * (d k : WI p) + -(c.tone^(m+1) * (n k : WI p)) - (q * (b k : WI p) + 0)
    rw [dk]
    have dvd : c.β.α ∣ q^(m+1) - c.tone^(m+1) := dvd_sub_comm.mpr (c.dvd_tone _)
    convert dvd_mul_of_dvd_left dvd (n k : WI p) using 1
    ring
  rw [← color_zero, ← color_zero,hy]
  refine ((a.soft_zero).like (mul_pos (by positivity) (interval_pos p)) ?_ _ _).symm
  intro k
  rw [Pi.zero_apply,zero_sub]
  apply neg_mem
  match k with
  | .inl _ => exact zero_mem _
  | .inr _ =>
    have := c.tone_bound (m+1)
    rw [Nat.cast_add,Nat.cast_one] at this
    exact neg_mem (Ideal.mul_mem_right _ _ this)

lemma bent_shallow (b : a.Bend) {z : S.Timbre p} (hz : TagSynch (interval p) z c.z) :
    Synch (interval p) (a.center z) (a.cm (a.bent b) z) := by
  have h := c.bent_synch 0 b (m:=0) (by simp)
  rw [bent_zero,Nat.cast_zero,zero_add,one_mul] at h
  exact (a.cm_synch hz 1).trans (h.trans (a.cm_synch hz _).symm)

lemma bend_net (t : ℝ) :
    ∃ B : Set a.Bend, B.Finite ∧
      ∀ b : a.Bend, ∃ d ∈ B, ∀ z, TagSynch t z c.z →
        Synch t (a.cm (a.bent d) z) (a.cm (a.bent b) z) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (t / interval p)
  rw [div_lt_iff₀ (interval_pos p)] at hm
  have : NeZero (p.val ^ m) := ⟨pow_ne_zero _ p.prop.ne_zero⟩
  let rep : (a.Reed → ZMod (p.val ^ m)) → a.Bend := fun x k => (x k).val
  refine ⟨Set.range rep, Set.finite_range _, fun b =>
    ⟨rep (fun k => b k),Set.mem_range_self _, fun z hz => ?_⟩⟩
  refine (a.cm_synch hz _).trans (((c.bent_synch _ _ (m:=m) ?_).mono
    (by linarith [interval_pos p])).trans (a.cm_synch hz _).symm)
  intro k
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [rep]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
