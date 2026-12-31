module

public import OAI.NumberTheory.Langlands.GM.Sled

/-!
# Slide along sled and monomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM


variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}

variable (p : Rig G) (l : List (Key G))


def drift (w : Weight G) (z : Snow G) : ℂ :=
  ∏ i ∈ l.toFinset, z i ^ hook i.val w

lemma drift_one (w) : drift l w 1 = 1 := by simp [drift]

lemma drift_zero (z) : drift l 0 z = 1 := by simp [drift]

private lemma glide_aux (hd : Diadem G) (nod : l.Nodup) (z : Snow G) (hz : ∀ i, z i ≠ 0) :
    ∃ y : Snow G, (∀ i, y i ≠ 0) ∧
      ∀ t : Tor G, (∀ i ∈ l, t i.val = y i) →
      ∃ r, torPoint t * sled p l 1 = sled p l z * torPoint r ∧
        ∀ w, t w = r w * drift l w z := by
  induction l with
  | nil => exact ⟨z,hz,fun t _ => ⟨t,by simp [sled_nil],by simp [drift]⟩⟩
  | cons i l ih =>
    obtain ⟨ni,nod⟩ := List.nodup_cons.mp nod
    obtain ⟨y,hy,h⟩ := ih nod
    let b (j : Key G) := if j = i then z i else y j * z i ^ hook i.val j.val
    have hb (j) : b j ≠ 0 := by
      unfold b
      split
      · exact hz i
      exact mul_ne_zero (hy j) (zpow_ne_zero _ (hz i))
    refine ⟨b,hb,fun t ht => ?_⟩
    have hi : t i.val = z i := by rw [ht i List.mem_cons_self]; simp [b]
    obtain ⟨s,es,hs⟩ := (p i).slide_right hd i.prop.toRoot t
    have hs' (w) : s w = t w / z i ^ hook i.val w := by rw [hs,hi]
    have val (j) (hj : j ∈ l) : s j.val = y j := by
      have hne : j ≠ i := fun e => ni (e ▸ hj)
      rw [hs', ht j (List.mem_cons_of_mem _ hj)]
      simp [b,hne,zpow_ne_zero _ (hz i)]
    obtain ⟨r,er,hr⟩ := h s val
    refine ⟨r,?_,fun w => ?_⟩
    · rw [sled_cons,sled_cons,← mul_assoc,← mul_assoc,(p i).scale_x,Pi.one_apply,mul_one,
        hi,mul_assoc ((p i).x _),es]
      simp only [mul_assoc, er]
    · have e : t w = s w * z i ^ hook i.val w := by
        rw [hs',div_mul_cancel₀ _ (zpow_ne_zero _ (hz i))]
      rw [e,hr]
      unfold drift
      rw [List.toFinset_cons,Finset.prod_insert (by simpa)]
      ring

lemma glide (hd : Diadem G) (nod : l.Nodup) (z : Snow G) (hz : ∀ i, z i ≠ 0) :
    ∃ t r, torPoint t * sled p l 1 = sled p l z * torPoint r ∧
      ∀ w, t w = r w * drift l w z := by
  obtain ⟨y,hy,h⟩ := glide_aux p l hd nod z hz
  obtain ⟨b,hb⟩ := key_free hd (fun i => Complex.log (y i))
  exact ⟨_, h (expTor b) (fun i _ => by rw [expTor_apply,hb,Complex.exp_log (hy i)])⟩

lemma Dominant.hook_nonneg (hd : Diadem G) {w : Weight G} (h : Dominant w) (i : Key G) :
    0 ≤ hook i.val w := (i.prop.toRoot.hook_nonneg hd w).mpr (h _ i.prop)

lemma drift_cont (hd : Diadem G) {w} (h : Dominant w) : Continuous (drift l w) :=
  continuous_finsetProd _ (fun i _ =>
    (continuous_apply i).zpow₀ _ (fun _ => .inr (h.hook_nonneg hd i)))

lemma drift_add (hd : Diadem G) {w v} (h : Dominant w) (h' : Dominant v) (z) :
    drift l (w+v) z = drift l w z * drift l v z := by
  unfold drift
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  obtain ⟨m,em⟩ := Int.eq_ofNat_of_zero_le (h.hook_nonneg hd i)
  obtain ⟨n,en⟩ := Int.eq_ofNat_of_zero_le (h'.hook_nonneg hd i)
  rw [map_add,em,en,← Int.natCast_add]
  simp only [zpow_natCast,pow_add]

lemma snow_dense {F R : Snow G → ℂ} (hF : Continuous F) (hR : Continuous R)
    (h : ∀ z, (∀ i, z i ≠ 0) → F z = R z) (z) : F z = R z :=
  closure_minimal (s := Set.univ.pi (fun _ : Key G => {(0:ℂ)}ᶜ))
    (t := {z | F z = R z}) (fun x hx => h x (fun i => hx i trivial))
    (isClosed_eq hF hR)
    ((dense_pi (Set.univ : Set (Key G)) (fun _ _ => dense_compl_singleton (0:ℂ))) z)

lemma drift_detect {F : Snow G → ℂ} (w) (hF : Continuous F) (hne : F 1 ≠ 0)
    (h : ∀ z, (∀ i, z i ≠ 0) → F z = drift l w z * F 1)
    (i) (hi : i ∈ l) : 0 ≤ hook i.val w := by
  by_contra! hn
  let z (x : ℂ) (j) := if j=i then x else 1
  have cz : Continuous z := continuous_pi (fun j => by
    dsimp [z]
    by_cases he : j = i
    · simp [he]; fun_prop
    · simp [he]; fun_prop)
  let T (x : ℂ) := x ^ (-hook i.val w) * F (z x)
  have ct : Continuous T :=
    (continuous_id.zpow₀ _ (fun _ => .inr (neg_nonneg.mpr hn.le))).mul (hF.comp cz)
  have he (x : ℂ) (hx : x ≠ 0) : T x = F 1 := by
    unfold T
    rw [h _ (fun j => by by_cases e : j=i <;> simp [z,hx,e])]
    have e : drift l w (z x) = x ^ hook i.val w := by
      unfold drift
      rw [Finset.prod_eq_single_of_mem i (by simpa)]
      · simp [z]
      · intro j _ hj; simp [z,hj]
    rw [e,zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero _ hx)]
  have : T 0 = F 1 :=
    closure_minimal (t := {x | T x = F 1}) (fun _ hx => he _ hx)
      (isClosed_eq ct continuous_const) ((dense_compl_singleton (0:ℂ)) 0)
  exact hne (this.symm.trans (by unfold T; rw [zero_zpow _ (neg_ne_zero.mpr hn.ne), zero_mul]))
