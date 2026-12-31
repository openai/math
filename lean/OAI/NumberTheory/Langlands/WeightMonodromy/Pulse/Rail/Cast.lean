module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Activate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Project

/-!
# Projected chain

Through-guards expense, activation, and comparison with clean integral
output. The cost may be made tiny by taking U a high power of X.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Chain NumberField
open Real hiding Angle

variable {X : ℝ} {W : Web} {K : GField}
    {s t : Set ℕ} {U H w : ℝ}

namespace Rail

variable [FineWeb W] {T : Rail X} {a b : T.Row K}

private lemma lane (hin : T.Input W s a b) (hst : Space s t)
    (wa : ∀ j, Fits (a j) w) (wb : ∀ j, Fits (b j) w)
    (hw : 0 ≤ w) (hU : GateLarge U) (cap : castWidth U T.m w ≤ U)
    {G} (hg : 0 ≤ G) (j) {k} (hk : k ≤ T.m) :
    ∃ (d : Deal W) (x : ℕ → Ω → 𝓞 K),
      d.Step s t (k * (K.d * chi W.δ G / U)) ∧ x 0 = a j ∧
      (∀ i ≤ k, Beam W t ((T.get j).strip T.m i) (x i)) ∧

      Fits (x k) (castWidth U k w) ∧
      ∀ i M, d.ask i M → ∀ l < k, Flame M ((T.get j).strip T.m (l+1)) G
        (x l * b j - x (l+1)) := by
  have hf := hU.log_nonneg
  induction k generalizing t with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    refine ⟨0, fun _ => a j, Deal.Step.zero hst.st,rfl,?_,(wa j).mono ?_,
      fun _ _ _ _ hl => (Nat.not_lt_zero _ hl).elim⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact (hin.anchor j).mono hst.st
    unfold castWidth
    push_cast
    linarith only [hf]
  | succ k ih =>
    obtain ⟨u,hsu,hut⟩ := hst.half
    obtain ⟨d,x,hd,e,bx,wx,ex⟩ := ih hsu (by omega)
    have ce : castWidth U (k+1) w = castWidth U k w + w + 36 * log U := by
      unfold castWidth; push_cast; ring
    have wc : castWidth U k w + w ≤ U := calc
      _ ≤ castWidth U (k+1) w := by rw [ce]; exact le_add_of_nonneg_right (by positivity)
      _ ≤ castWidth U T.m w := by unfold castWidth; gcongr
      _ ≤ U := cap
    obtain ⟨d',y,hd',by',wy,ey⟩ :=
      project (W:=W) hut ((T.good j).sector_strip T.le hk) hU hg
        (by unfold castWidth; positivity) wc
        ((bx k le_rfl).uses.map₂ ((hin.drive j).mono hsu.st).uses (· * ·))
        (wx.mul (wb j))
    rw [ce,Nat.cast_succ,add_mul,one_mul]
    refine ⟨d+d',fun l => if l ≤ k then x l else y,hd.add hd',
      by dsimp only; rw [ite_eq_left (Nat.zero_le _),e], ?_, by simpa using wy, ?_⟩
    · intro i hi; rcases hi.eq_or_lt with rfl|h
      · simpa using by'
      dsimp only; rw [ite_eq_left (Nat.le_of_lt_succ h)]
      exact (bx i (Nat.le_of_lt_succ h)).mono hut.st
    intro i M h l hl
    have ll : l ≤ k := Nat.le_of_lt_succ hl
    dsimp only; rw [ite_eq_left ll]
    split
    · exact ex i M h.1 l (by omega)
    have e : l=k := by omega
    rw [e,← neg_sub]
    exact (ey i M h.2).neg

/-- The projection through guards has produced z. -/
def Cast (T : Rail X) {W : Web} {i} (M : Model (W.B i)) (a b : T.Row K)
    (H : ℝ) (z : Ω → 𝓞 K) : Prop :=
  ∃ y : Fin T.n → ℕ → Ω → 𝓞 K, z = ∑ j, y j T.m ∧
    (∀ j, y j 0 = a j) ∧
    ∀ j, Path M (T.get j) T.m (boost X T.m H) (b j) (y j)

lemma cast (hin : T.Input W s a b) (hst : Space s t)
    (wa : ∀ j, Fits (a j) w) (wb : ∀ j, Fits (b j) w)
    (hw : 0 ≤ w) (hU : GateLarge U) (cap : castWidth U T.m w ≤ U)
    (hH : 0 ≤ H) {u} (cnt : T.n ≤ exp u) :
    ∃ (d : Deal W) (z : Ω → 𝓞 K),
      d.Step s t (castFee X W K T.m U H) ∧ Uses t z ∧
      Fits z (castWidth U T.m w + u) ∧
      ∀ i M, d.ask i M → T.Cast M a b H z := by
  let G := boost X T.m H
  have hg : 0 ≤ G := boost_nonneg T.large hH _
  let P j (d : Deal W) := ∃ y : ℕ → Ω → 𝓞 K,
    y 0 = a j ∧ Beam W t ((T.get j).strip T.m T.m) (y T.m) ∧
    Fits (y T.m) (castWidth U T.m w) ∧
    ∀ i M, d.ask i M → Path M (T.get j) T.m G (b j) y
  let loss := T.m * (K.d * chi W.δ G / U)
  obtain ⟨d,hd,h⟩ := parallel hst Finset.univ P (fun _ => loss) (by
    intro j _ r hsr hrt
    obtain ⟨d,y,hd,e,g,wy,ey⟩ := lane hin hsr wa wb hw hU cap hg j le_rfl
    exact ⟨d,hd,y,e,(g _ le_rfl).mono hrt,wy,fun i M hm =>
      ⟨(hin.drive j).typed i M,fun hj => (g _ hj).typed i M,fun hj => ey i M hm _ hj⟩⟩)
  choose y e g wy ey using (show ∀ j, P j (d j) from (fun j => h j (Finset.mem_univ _)))
  have pkt : Packet W t _ (fun j => y j T.m) := g
  refine ⟨_,_,hd.weaken ?_,pkt.uses_sum,Fits.sum (fun j _ => wy j) (by simpa using cnt),?_⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right T.bound
    have hu : 0 < U := lt_of_lt_of_le (by norm_num) hU.1
    have hc := chi.nonneg W.nonneg hg
    unfold loss; positivity
  exact fun i M hm => ⟨y,rfl,e,fun j => ey j i M
    ((Deal.ask_sum ..).mp hm j (Finset.mem_univ _))⟩

variable {i} {M : Model (W.B i)} {z : Ω → 𝓞 K}

lemma Cast.activate {k d : ℕ} {p : ℕ} [Fact p.Prime] {σ : K →+* Cp p}
    {S : Slots (W.B i).geo K} {J I : Band K.G}
    (hc : T.Cast M a b H z) (g : Slots.Active (W.B i) S σ)
    (hd : 1 ≤ d) (hH : 0 ≤ H) (bands : Ladder X T.m σ J I)
    (ha : ∀ j, Warm M (anchorHeat X T.m k d H) (a j))
    (hb : M.Ear (S.ramp I Set.univ d (feed X T.m H)) (∑ j, b j)) :
    M.Ear (S.ramp J Set.univ k H) z := by
  obtain ⟨y,rfl,e,h⟩ := hc
  exact ear_sum fun j _ => (h j).activate g (T.good j) T.le hd hH bands
    (by rw [e]; exact ha j)
    (T.sep.step (fun j => (h j).drive) g hb j)

lemma Cast.peel {b' : T.Row K}
    (hc : T.Cast M a b H z) (hin : T.Input W s a b') (q n : ℕ) (hH : 0 ≤ H)
    (hb : ∀ j, Warm M (boost X T.m H) (b j - (W.p : Ω → 𝓞 K)^q * b' j)) :
    Warm M H (digits W.p n (z - (W.p : Ω → 𝓞 K)^(q*T.m) * T.clean W n a b')) := by
  obtain ⟨_,rfl,e,h⟩ := hc
  exact hin.peel q n hH h e hb

lemma Cast.peel_short {b' : T.Row K}
    (hc : T.Cast M a b H z) (hin : T.Input W s a b') (q n : ℕ) (hH : 0 ≤ H)
    (hb : ∀ j, Warm M (boost X T.m H) (b j - (W.p : Ω → 𝓞 K)^q * b' j)) :
    Warm M H (digits W.p (q*T.m+n) (z - (W.p : Ω → 𝓞 K)^(q*T.m) * T.clean W n a b')) := by
  obtain ⟨_,rfl,e,h⟩ := hc
  exact hin.peel_short q n hH h e hb

lemma Cast.peel_exact (hc : T.Cast M a b H z) (hin : T.Input W s a b)
    (n : ℕ) (hH : 0 ≤ H) :
    Warm M H (digits W.p n (z - T.clean W n a b)) := by
  simpa using hc.peel hin 0 n hH (fun j => by rw [pow_zero,one_mul,sub_self]; exact Warm.zero)

end Rail
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
