module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glaze
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Harmonic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height

/-!
# Moving tags and vertices at panel speed
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Coil Fr Real MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {X Y : l.Plate a s}
  {d : S.Dial} {t j : ℝ} {f : S.clock.Panel → ℝ}
local notation "P" => ((p : ℕ) : ℝ)

lemma last_cases :
    (IsEmpty S.Leg ∧ Fin.last _ = (0 : (a.profile s).Vertex)) ∨
    ∃ i : (a.profile s).Leg, Fin.last _ = i.succ := by
  rcases Fin.eq_zero_or_eq_succ (Fin.last ((a.profile s).word.length)) with e|⟨i,e⟩
  · have le := congrArg Fin.val e
    rw [Fin.val_last,Fin.val_zero] at le
    change (a.arr s).profile.word.length = 0 at le
    exact .inl ⟨⟨fun i => by have := ((a.arr s).legEquiv.symm i).isLt; omega⟩,e⟩
  · exact .inr ⟨_,e⟩

lemma end_to_start (hx : X.Realized) (hy : Y.Realized) {r}
    (h : ∀ e, Mate r (X.vertex (Fin.last _) e) (Y.vertex (Fin.last _) e)) (e) :
    Mate (P*r) (X.vertex 0 e) (Y.vertex 0 e) := by
  rw [mate_iff (hx.start ..) (hy.start ..),mate_twist,zpow_one,
    mul_div_cancel_left₀ _ (by exact_mod_cast p.prop.ne_zero)]
  exact h _

lemma start_void (hx : X.Realized) (hy : Y.Realized) (hc : X.Near Y f)
    (he : IsEmpty S.Leg) (hl : Fin.last _ = (0 : (a.profile s).Vertex)) (z e) :
    Mate z (X.vertex 0 e) (Y.vertex 0 e) := by
  obtain ⟨r,hr,h⟩ := hc.empty he
  have hs (n : ℕ) (e) : Mate (P^n*r) (X.vertex 0 e) (Y.vertex 0 e) := by
    induction n generalizing e with
    | zero => rw [pow_zero,one_mul]; exact h.mate e
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact end_to_start hx hy (by rw [hl]; exact ih) e
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (z/r)
    (by exact_mod_cast p.prop.one_lt : 1 < P)
  exact (hs n e).mono ((div_le_iff₀ hr).mp hn.le)

structure Rhyme (X Y : l.Plate a s) (d : S.Dial) (t j : ℝ) (f : S.clock.Panel → ℝ) :
    Prop where
  hx : X.Realized
  hy : Y.Realized
  hd : d.Sorted p a s
  ht : 0 < t
  hc : X.Near Y f
  hf (i) : t * exp j * S.clock.speed d.color i ≤ f i


namespace Rhyme

variable (h : Rhyme X Y d t j f)
include h

lemma pos (i) : 0 < f i := by
  have := h.ht
  exact lt_of_lt_of_le (by unfold ClockData.speed ClockData.len; positivity) (h.hf i)

lemma fee {r i} (hr : d.color (S.clock.onset i) ≤ r) (u) :
    t * exp (-u) ≤ P^after p r (u+j) * f i := by
  refine after_fee p (h.pos i).le (le_trans ?_ (h.hf i)) _
  rw [ClockData.speed,ClockData.len, ← exp_neg,mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) h.ht.le

local notation "ix" => Arrangement.legEquiv (QuakeShape.arr a s)

lemma postLeg (i : (a.profile s).Leg) (e) :
    Mate (f (.inl (ix i))) (X.vertex i.succ e) (Y.vertex i.succ e) :=
  (h.hc.close (.inl i)).mate e

attribute [local instance] degreeAPI

lemma degree_eq : X.degree = Y.degree := by
  unfold degree vertexDeg
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨r,hr,h⟩ : ∃ r > 0, Mate r
      (X.vertex (Fin.last _) (S.idxEmb i)) (Y.vertex (Fin.last _) (S.idxEmb i)) := by
    rcases last_cases (a:=a) (s:=s) with ⟨he,hl⟩ | ⟨k,hk⟩
    · rw [hl]; exact ⟨_,one_pos,start_void h.hx h.hy h.hc he hl ..⟩
    · rw [hk]; exact ⟨_,h.pos _,h.postLeg ..⟩
  exact le_antisymm (h.2.deg_le hr) (h.1.deg_le hr)


variable (u : ℝ)

lemma vertex {w : S.Leg → ℝ} (hw : ∀ i, d.t₁ i ≤ w i) {k i}
    (hat : Cursor.At (a.arr s) p w (u+j) k i) (e) :
    Mate (t * exp (-u) / P^k) (X.vertex i e) (Y.vertex i e) := by
  have hp : 0 < P := by exact_mod_cast p.prop.pos
  have hf (m : (a.profile s).Leg) :
      t * exp (-u) ≤ P^(if m.val < i.val then k else k+1) * f (.inl (ix m)) := by
    rw [← hat]
    exact h.fee (hw _) _
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m,rfl⟩
  · rcases last_cases (a:=a) (s:=s) with ⟨he,hl⟩ | ⟨m,hm⟩
    · exact start_void h.hx h.hy h.hc he hl ..
    · refine (end_to_start h.hx h.hy (r:=f (.inl (ix m)))
        (by rw [hm]; exact h.postLeg m) e).mono ((div_le_iff₀' (zpow_pos hp _)).mpr ?_)
      simpa [zpow_add₀ hp.ne',mul_assoc] using hf m
  · refine (h.postLeg m e).mono ((div_le_iff₀' (zpow_pos hp _)).mpr ?_)
    simpa using hf m

lemma single_eq {i r} (hr : d.color (S.clock.onset i) ≤ r) :
    Sound (t * exp (-u)) (single (X.z i) r (u+j)) (single (Y.z i) r (u+j)) := by
  have hc := Sound.of_associate (h.hc.tag i)
  apply (sndRel _).div _ ((sndRel _).refl _)

  obtain ⟨_,_,x⟩ := h.hx
  obtain ⟨_,_,y⟩ := h.hy
  rw [x.z,y.z] at hc ⊢
  exact (hc.load_eq _ _ (h.pos i) _).mono (h.fee hr u)

lemma amp (b) :
    Sound (t * exp (-u)) (amplitude d X.z b (u+j)) (amplitude d Y.z b (u+j)) := by
  rw [amplitude_eq,amplitude_eq]
  refine Sound.prod (fun i => ?_) _
  by_cases hi : d.mult i = 0
  · rw [hi,pow_zero,pow_zero]; exact (sndRel _).refl _
  · exact (sndRel _).pow _ (h.single_eq u (h.hd.le_time i hi))

lemma peel [HaveBridge] (b) :
    Mate (t * exp (-u)) (X.peel d b (u+j)) (Y.peel d b (u+j)) := by
  cases b with
  | none =>
    refine (h.amp u none).act ((mate_mainAt ..).mpr ⟨?_,?_⟩)
    · refine h.vertex u (fun i => ?_) (h.hd.toReady.read _).std
      unfold Dial.std; split
      · exact h.hd.leg _
      · exact le_rfl
    · refine h.vertex u (fun i => ?_) (h.hd.toReady.read _).dual
      unfold Dial.dual; split
      · exact le_rfl
      · exact h.hd.leg _
  | some i =>
    refine (h.amp u (some i)).act ((mate_auxAt ..).mpr (fun _ => ?_))
    have hp : 0 < P := by exact_mod_cast p.prop.pos
    exact ((h.hc.close (.inr i)).mate ()).mono
      ((div_le_iff₀' (zpow_pos hp _)).mpr (h.fee (i:=.inr i) le_rfl u))


end Rhyme

public lemma see_near [HaveRep] [HaveBridge] (hx : X.Realized) (hy : Y.Realized)
    (hh : toAuto X.h = toAuto Y.h)
    (hd : d.Sorted p a s) (ht : 0 < t) (hc : X.Near Y f)
    (hf : ∀ i, t * exp j * S.clock.speed d.color i ≤ f i) (b) :
    (X.path d b j).See (Y.path d b j) 1 t := by
  have h : Rhyme X Y d t j f := ⟨hx,hy,hd,ht,hc,hf⟩
  exact see_rebase hh h.degree_eq (fun u _ => h.peel u b)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

