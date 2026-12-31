module

public import OAI.NumberTheory.Langlands.Probe.Pure.Inbox
public import OAI.NumberTheory.Langlands.Probe.MeshStack
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.DG.Strict.Adjoint
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# A common-root witness

A bridge structure, Unfold, used in the multi-axis construction.
Through one map both price families display (with a scaling) in the
same unfolded Euler unit-axes family, at root offsets: staggered vs
equal. This simultaneously settles continuity and a uniform quantitative
bound on the discrepancy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG Filter Topology
open Root

abbrev Times (ι : Type) (A : DGCat.{0}) [Stable A] := (ι → ℂ) → Tick A.triCat

variable {ι κ : Type}

def stairs (rt : κ → ι) (s : κ → ℕ) (z : ι → ℂ) : κ → ℂ :=
  fun k => z (rt k) - s k

def sheets (rt : κ → ι) (z : ι → ℂ) : κ → ℂ :=
  fun k => z (rt k) + 1

lemma stairs_upper (rt : κ → ι) (s : κ → ℕ) {z} (hz : z ∈ upper) :
    stairs rt s z ∈ upper :=
  fun k => by simpa [stairs] using hz (rt k)

lemma sheets_upper (rt : κ → ι) {z} (hz : z ∈ upper) :
    sheets rt z ∈ upper :=
  fun k => by simpa [sheets] using hz (rt k)

variable {A : DGCat.{0}} [Stable A]

def Unfold (n : ℕ) (V W : Times ι A) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (rt : κ → ι) (s : κ → ℕ)
    (B : DGCat.{0}) (_ : Stable B) (F : A ⟶ B) (r : ℝ)
    (R : Times κ B) (C : TriCat.{0}) (Γ : _) (P : Price C),
    Fintype.card κ = n ∧ (∀ k, s k < n) ∧ 0 < r ∧
    Banner (units κ) Γ P (fun z => (R z).val) ∧
    (∀ z ∈ upper, F.Shows (V z).val (R (stairs rt s z)).val r) ∧
    (∀ z ∈ upper, F.Shows (W z).val (R (sheets rt z)).val r)

variable {n : ℕ} {V W : Times ι A}

lemma Unfold.continuousOn (u : Unfold n V W) :
    ContinuousOn (fun z => (W z).val) upper := by
  obtain ⟨_,_,rt,_,_,_,_,_,_,_,_,_,_,_,p,h,_,w⟩ := u
  exact pull_continuousOn (inv_pos.mpr p) (fun z hz => (w z hz).display')
    (h.continuousOn.comp (f := sheets rt) (by unfold sheets; fun_prop)
      (fun _ => sheets_upper _))

def buffer (n : ℕ) : ℝ := n * (Price.brody n * n)

lemma Unfold.close [Price.Brody] (u : Unfold n V W)
    {z} (hz : z ∈ upper) {M : ℝ} (b : ∀ i, (z i).im⁻¹ ≤ M) :
    (V z).val.Close (W z).val (buffer n * M) := by
  obtain ⟨κ,_,rt,s,_,_,_,_,_,_,_,_,card,lt,_,h,v,w⟩ := u
  apply (v z hz).close (w z hz)
  apply (h.close (stairs_upper rt s hz) (sheets_upper rt hz)).mono
  have d : dim (units κ) = n := by simp [dim,units,card]
  have pos := zero_le_one.trans (Price.Brody.bound n).one_le
  calc
    _ ≤ ∑ _k : κ, Price.brody n * n * M := by
      unfold motion
      rw [d]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have le : ‖sheets rt z k - stairs rt s z k‖ ≤ n := by
        rw [show sheets rt z k - stairs rt s z k = ((s k + 1 : ℕ) : ℂ) by
          unfold stairs sheets; push_cast; ring,Complex.norm_natCast]
        exact_mod_cast lt k
      rw [show min (stairs rt s z k).im (sheets rt z k).im = (z (rt k)).im by
        simp [stairs,sheets],div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left le pos) (b _)
        (inv_nonneg.mpr (hz _).le) (by positivity)
    _ = buffer n * M := by simp [card,buffer,mul_assoc]

lemma Unfold.pull (u : Unfold n V W)
    {A' : DGCat.{0}} [Stable A'] {V' W' : Times κ A'}
    (j : ι → κ) (G : Enh A' A)
    (l : ∀ z ∈ upper, (V' z).val.Display (V (z ∘ j)).val G.h)
    (m : ∀ z ∈ upper, (W' z).val.Display (W (z ∘ j)).val G.h) :
    Unfold n V' W' := by
  obtain ⟨_,_,rt,_,_,_,F,r,_,_,_,_,card,lt,p,h,v,w⟩ := u
  refine ⟨_,inferInstance,j ∘ rt,_,_,inferInstance,DMap.mk G ≫ F,1*r,
    _,_,_,_,card,lt,mul_pos one_pos p,h,?_,?_⟩
  · intro z hz
    exact (DMap.shows_one.mpr ((l z hz).of_iso (DMap.hMk G).symm)).trans
      (v _ (fun _ => hz _))
  · intro z hz
    exact (DMap.shows_one.mpr ((m z hz).of_iso (DMap.hMk G).symm)).trans
      (w _ (fun _ => hz _))

lemma Unfold.zero [Fintype ι] [IsEmpty ι] {C : TriCat.{0}} {P : Price C}
    {Γ} (h : Banner (units ι) Γ P (fun z => (V z).val)) :
    Unfold 0 V V := by
  refine ⟨ι,inferInstance,id,0,A,inferInstance,𝟙 A,1,V,_,_,_,by simp,
    fun k => isEmptyElim k,one_pos,h,?_,?_⟩
  · intro z _
    rw [show stairs id 0 z = z from Subsingleton.elim ..]
    exact DMap.Shows.refl _
  · intro z _
    rw [show sheets id z = z from Subsingleton.elim ..]
    exact DMap.Shows.refl _

variable [ForecastAPI]

/-- Tick-valued Euler forecast. -/
abbrev me [Fintype κ] (d : κ → ℕ) (P : Tick A.triCat) (z : κ → ℂ) :
    Tick (D d A) :=
  (forecasted d A).run P z

abbrev plus (d : ℕ) (V : Times ι A) :
    Times (Unit ⊕ ι) (cat ℤ (one d) A) :=
  fun z => me (one d) (V (z ∘ Sum.inr)) (z ∘ Sum.inl)

variable [Price.RelationAPI] [SeedAPI] [PusherAPI]
    [OrchidAPI.{0}] [RectangleAPI.{0}] [Price.DiagPeakAPI]

set_option backward.isDefEq.lazyProjDelta false in
private lemma readings (d : ℕ) (A : DGCat.{0}) [Stable A] :
    ∃ G : cat ℤ (one d) A ⟶ cat ℤ (dims d) A, ∀ P : Tick A.triCat, ∀ z ∈ upper,
      G.Shows (me (one d) P z).val (me (dims d) P (wave d z)).val (mult d) ∧
      ∃ Q : Tick (D (one d) A), Day (one d) P.val z Q.val ∧
        G.Shows Q.val (me (dims d) P (flat d z)).val (mult d) := by
  obtain ⟨U⟩ := PusherAPI.exists_up d A
  obtain ⟨H,_,e,_⟩ := (harvest d A).lift_left U.adj (cat ℤ (one d) A).eta
  have e' : H.h = U.up := by rw [e,DGCat.eta_h]; rfl
  have show_up {Q : Price (D (one d) A)} {R : Price (D (dims d) A)}
      (s : Q.Display (R.scale (rateUp d) 0) U.up) :
      (DMap.mk H).Shows Q R (mult d) := by
    apply DMap.shows_of_display (mult_real d)
    rw [← e'] at s
    have t := (s.of_iso (DMap.hMk H).symm).scale (mult_real d) 0
    rw [R.scale_scale (rateUp_pos _) (mult_real _),rateUp,
      inv_mul_cancel₀ (mult_real d).ne', add_zero,R.scale_one] at t
    exact t
  refine ⟨_,fun P z hz => ⟨show_up (root_euler U P hz),?_⟩⟩
  obtain ⟨Q,q,s⟩ := root_pure U P hz
  exact ⟨Q,q,show_up s⟩

set_option backward.isDefEq.lazyProjDelta false in
lemma Unfold.plus (u : Unfold n V W) (d : ℕ) :
    ∃ W' : Times (Unit ⊕ ι) (cat ℤ (one d) A),
      Unfold (d+n) (Pure.plus d V) W' ∧
      ∀ z ∈ upper, Day (one d) (W (z ∘ Sum.inr)).val (z ∘ Sum.inl) (W' z).val := by
  obtain ⟨G,g⟩ := readings d A
  have pure (z : Unit ⊕ ι → ℂ) :
      ∃ Q : Tick (D (one d) A), z ∈ upper →
        Day (one d) (W (z ∘ Sum.inr)).val (z ∘ Sum.inl) Q.val ∧
        G.Shows Q.val
          (me (dims d) (W (z ∘ Sum.inr)) (flat d (z ∘ Sum.inl))).val (mult d) := by
    by_cases hz : z ∈ upper
    · exact (g _ _ (fun _ => hz _)).2.imp (fun _ h _ => h)
    · exact ⟨Pure.plus d V z,fun h => (hz h).elim⟩
  choose W' wp using pure
  refine ⟨W',?_,fun z hz => (wp z hz).1⟩
  obtain ⟨κ,t,rt,s,B,_,F,r,R,C,Γ,P,card,lt,p,h,v,w⟩ := u
  let R' : Times (Fin d ⊕ κ) (cat ℤ (dims d) B) :=
    fun z => me (dims d) (R (z ∘ Sum.inr)) (z ∘ Sum.inl)
  have h' := h.stack (fun x => meshForecast (dims d) (R x))
  rw [show Sum.elim (dims d) (units κ) = units _ by ext i; cases i <;> rfl] at h'
  refine ⟨Fin d ⊕ κ,inferInstance,Sum.elim (fun _ => .inl ()) (Sum.inr ∘ rt),
    Sum.elim Fin.val s,_,inferInstance,G ≫ F.diag (shape ℤ (dims d)),_,
    R',_,_,_,by simp [card],?_,mul_pos (mult_real d) p,h',?_,?_⟩
  · rintro (i | k)
    · exact lt_of_lt_of_le i.isLt (by omega)
    · exact lt_of_lt_of_le (lt k) (by omega)
  · intro z hz
    have l : z ∘ Sum.inl ∈ upper := fun _ => hz _
    exact (g _ _ l).1.trans (shows_mesh (dims d) (v (z ∘ Sum.inr) (fun _ => hz _)) (wave_upper l))
  · intro z hz
    have l : z ∘ Sum.inl ∈ upper := fun _ => hz _
    exact (wp z hz).2.trans (shows_mesh (dims d) (w (z ∘ Sum.inr) (fun _ => hz _)) (flat_upper l))

end OAI.NumberTheory.Langlands.Probe.Pure
