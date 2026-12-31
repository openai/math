module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilFire

/-!
# Single coordinate kick

Gauge stabilizing a predecessor while shifting the indicated shear
coordinate by a dose. At a crossing, stabilize both predecessors
using the separating scalar.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}


open Exchange

variable {A : Arena p} {P : Set A.Point}
variable {B : Band q r} {X : q.Loupe r} {y : q.Pair} {Z : Piece q A}
  {a : Recipe q r A} {x : unitBall A.B}


abbrev α (q : l.Quake) (j) := (q.tag j).α

open _root_.WittVector

lemma separate (B : Band q r) (i : S.clock.Osc) (j : S.clock.Panel) (t)
    (h : Separates (q.tag i.1) (q.tag j) t) (le : -Real.log ‖t‖ ≤ B.c) :
    ∃ z ∈ Tags.integralDepth p (Grain p) (B.lag i),
      α q i.1 ∣ B.scale i - z ∧ α q j ∣ z := by
  have nt : t.val ≠ 0 := fun e => h.ne (Subtype.ext e)
  have d : ‖(B.b i).val / t.val‖ ≤ Real.exp (-B.lag i) := by
    rw [norm_div]
    change ‖B.b i‖ / ‖t‖ ≤ _
    rw [B.norm, div_le_iff₀ (norm_pos_iff.mpr h.ne)]
    rw [← Real.exp_log (norm_pos_iff.mpr h.ne), ← Real.exp_add,Real.exp_le_exp]
    unfold Band.lag
    linarith
  have pos := B.flat.trans_le (B.lag_ge i)
  let u : unitBall (Grain p) := ⟨_, d.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr pos.le))⟩

  have e : B.scale i = teichmuller p u * teichmuller p t := by
    have : u * t = B.b i := Subtype.ext (div_mul_cancel₀ _ nt)
    rw [← map_mul,this]
    rfl
  obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp h.mem
  refine ⟨teichmuller p u * (b * α q j),
    Ideal.mul_mem_right _ _ (Tags.teich_integralDepth.mpr d), ?_, by rw [← mul_assoc]; exact dvd_mul_left .. ⟩
  rw [e,← eq,mul_add,add_sub_cancel_right]
  rw [← mul_assoc]; exact dvd_mul_left ..

lemma tint_val (q : l.Quake) (r : S.Reading) (A : Arena p) (j) :
    algebraMap (A0 A) (AF A) (ic A (α q j)) = (tint q r A j).val := by
  simp [tint,arenaTags,arenaTag,QuakeShape.spot,Tags.ofTag_z,Tag.z_val,ic,α]

lemma affordable (hx : ∀ w ∈ P, w.eval x = 0) {z s} (hz : z ∈ Tags.integralDepth p (Grain p) s)
    {I} (ht : Test P s I) :
    ic A z * teichmuller p x ∈ I.comap (algebraMap (A0 A) (AF A)) := by
  rcases ht with rfl|⟨w,hw,rfl⟩
  · rw [Tags.comap_depth]
    exact Ideal.mul_mem_right _ _ (by simpa using Tags.map_integralDepth A.bound hz)
  · change Witt.Frame.map _ w.bound (algebraMap (A0 A) (AF A) _) = 0
    simp [Witt.Frame.map_algebraMap,hx w hw]

def spot (q : l.Quake) (r : S.Reading) (i : S.clock.Osc) (z : A0 A)
    (m : (q.shape.mark r i.1).UpperIdx) : A0 A := by
  classical
  exact if m = Coord q r i then z else 0


def bump (B : Band q r) (i : S.clock.Osc) (x : unitBall A.B) :=
  spot q r i (dose B i x)

structure Kick (B : Band q r) (X : q.Loupe r) (P : Set A.Point) (Z : Piece q A)
    (a : Recipe q r A) (i : S.clock.Osc) (x : unitBall A.B)
    (g : q.shape.InkFrame r i.1 (AF A)) : Prop where
  mild : Mild P (B.lag i) g
  fixes : g • Z.pre r i.1 = Z.pre r i.1
  success : ∃ f, Pivot (q.shape.mark r i.1) (tint q r A i.1) (Z.pre r i.1) (g • Z.out r i.1)
      f (a i.1 + bump B i x) ∧
    ∀ k, Gauge.Congr (AD A (B.hi ⟨i.1,k⟩)) (Gauge.map (inc A) (X.frame i.1)) f

def Connected (t : A0 A) {n : ℕ} {E : Type} (L M : Coset n E (A0 A) (AF A)) :=
  ∃ (s : Step n E), ∃ z, algebraMap (A0 A) (AF A) t = Units.val z ∧
    (s.Modifies z L M ∨ s.Modifies z M L)

lemma kickWith (i : S.clock.Osc) (h : Coated B X Z i.1 (a i.1)) (hx : ∀ w ∈ P, w.eval x = 0)
    {z} (hz : z ∈ Tags.integralDepth p (Grain p) (B.lag i))
    (he : α q i.1 ∣ B.scale i - z) :
    ∃ g, Kick B X P Z a i x g ∧ ∀ t, t ∣ z →
      ∀ M, Connected (ic A t) (Z.pre r i.1) M → g • M = M := by

  obtain ⟨f,hf,hg⟩ := h
  let e := spot q r i (ic A z * teichmuller p x)
  refine ⟨_,⟨?_,hf.fixes e,f,hf.shift (tint_val ..) ?_,hg⟩,?_⟩
  · intro I hI
    apply hinge_depth
    intro m
    unfold e spot
    split
    · exact affordable hx hz hI
    · exact zero_mem _
  · intro m
    unfold bump e spot dose
    split
    · rw [← sub_mul,← map_sub]
      exact dvd_mul_of_dvd_left (map_dvd (ic A) he) _
    · simp
  · rintro t hd M ⟨s,w,hz,hw⟩
    rw [← hf.pre] at hw
    apply fixes_neighbor s hz hw
    intro m
    unfold e spot
    split
    · exact dvd_mul_of_dvd_left (map_dvd (ic A) hd) _
    · exact dvd_zero _

lemma kick (i : S.clock.Osc) (h : Coated B X Z i.1 (a i.1)) (hx : ∀ w ∈ P, w.eval x = 0) :
    ∃ g, Kick B X P Z a i x g := by
  obtain ⟨g,k,-⟩ := kickWith (a := a) i h hx
    (Tags.intDepth_anti (sub_le_self _ B.toll.1) (B.scales i)) (by simp)
  exact ⟨g,k⟩


abbrev Piece.input (Z : Piece q A) (s) (i) := (Z.w s).lat (src (q.arr s) i)

lemma flip_neighbor {i j s t} (e : Flip q s t i j) (Z : Piece q A) :
    Connected (ic A (α q (.inl j))) (Z.input s i) (Z.input t i) := by
  unfold Piece.input
  rw [Z.meet e.first, ← e.symm.middle]
  exact ⟨_,_,tint_val q (fun _ => t) A (.inl j), .inl ((Z.w t).leg (pos _ j))⟩

lemma legKick (i k) (h : Coated B X Z (.inl i) (a (.inl i))) (hx : ∀ w ∈ P, w.eval x = 0) :
    ∃ g : Gauge S.n S.Emb (AF A), Kick B X P Z a ⟨.inl i,k⟩ x g ∧
      ∀ s, g • Z.input s i = Z.input s i := by
  let s := own r i
  obtain ⟨t,hne⟩ : ∃ t, s ≠ t := ⟨!s, by simp⟩
  suffices ∃ g : Gauge S.n S.Emb (AF A), Kick B X P Z a ⟨.inl i,k⟩ x g ∧
      g • Z.input t i = Z.input t i by
    obtain ⟨g,hg,ht⟩ := this
    refine ⟨g,hg,fun u => ?_⟩
    rcases bool_or hne u with e|e
    · rw [e]; exact hg.fixes
    · rw [e]; exact ht

  rcases cut_split B.toll s t i with hm|⟨j,e,w,sep,le⟩
  · obtain ⟨g,hg⟩ := kick (a := a) ⟨.inl i,k⟩ h hx
    refine ⟨g,hg,?_⟩
    unfold Piece.input
    rw [← Z.meet hm.1]; exact hg.fixes
  · obtain ⟨z,hz,he,hj⟩ := separate B ⟨.inl i,k⟩ _ w sep le
    obtain ⟨g,hg,hm⟩ := kickWith (a := a) ⟨.inl i,k⟩ h hx hz he
    refine ⟨g,hg,hm _ hj _ ?_⟩
    rcases e with e|e
    · exact flip_neighbor e Z
    · obtain ⟨u,w,h,hn⟩ := flip_neighbor e.symm Z
      exact ⟨u,w,h,hn.symm⟩
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
