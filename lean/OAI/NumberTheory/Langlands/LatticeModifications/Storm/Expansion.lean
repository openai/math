module
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.LegSpeed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Span

/-!
# Auxiliary columns for a shared speed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Storm
open FieldSetup Twilight Supply
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p p' : Nat.Primes} {s : Style S} {f : Face} {x : Col → S.clock.Color}
    {w : S.clock.Panel → ℝ}

private lemma short_mono (h : s.Short p f x) (le : p.1 ≤ p'.1) : s.Short p' f x := by
  have pos : 0 < (p.1 : ℝ) := by exact_mod_cast p.2.pos
  have log : Real.log p.1 ≤ Real.log p'.1 := Real.log_le_log pos (by exact_mod_cast le)
  have sub : Set.Icc shutter (shutter + Digit.logP p) ⊆
      Set.Icc shutter (shutter + Digit.logP p') :=
    Set.Icc_subset_Icc le_rfl (by unfold Digit.logP; linarith only [log])
  exact {
    clear := fun c hc => ⟨(h.clear c hc).1,
      fun i j i' j' => ((h.clear c hc).2 i j i' j').trans_le log⟩
    band := fun c hc i => sub (h.band c hc i)
    aux := fun c hc i v j => sub (h.aux c hc i v j) }

private lemma expand (l : S.Scope p) (h : s.Short p f x)
    (speed : S.clock.Native p (s.a.order false) w) (a b : ℕ) :
    ∃ (f' : Face) (y : Col → S.clock.Color) (k : ℕ) (q : ℚ),
      f ⊆ f' ∧ (∀ c ∈ f, y c = x c) ∧ s.Short p f' y ∧
      (a,k) ∈ f' ∧ (b,k) ∈ f' ∧ y (a,k) = y (b,k) ∧
      0 < q ∧ ∀ i, S.clock.speed (y (a,k)) (.inl i) = q * w (.inl i) := by
  obtain ⟨q,t, pos, strict, spread, leg, aux, vel⟩ :=
    speed.leg_speed_aux_real p.2.pos shutter
  obtain ⟨k,fresh⟩ := Infinite.exists_notMem_finset (f.image Prod.snd)
  have fresh' (n) : (n,k) ∉ f :=
    fun hn => fresh (Finset.mem_image.mpr ⟨_,hn,rfl⟩)
  refine ⟨insert (a,k) (insert (b,k) f),
    fun c => if c ∈ f then x c else t,k,q,
    fun _ hc => by simp [hc], fun c hc => by simp [hc],?_,
    by simp, by simp, by simp [fresh'],pos,by simpa only [ite_eq_right (fresh' a)]⟩
  have fit (i) : S.AuxSpans p t i := FieldSetup.auxSpans l (fun j =>
    ⟨(by norm_num : (-1/4 : ℝ) ≤ 0).trans (aux i j).1.le, (aux i j).2.le⟩)
  constructor
  · intro c _
    dsimp only
    split
    · exact h.clear c ‹_›
    exact ⟨strict,spread⟩
  · intro c _ i
    split
    · exact h.band c ‹_› i
    rcases i with ⟨i|i,j⟩
    · exact ⟨(leg i j).1.le,(leg i j).2.le⟩
    · exact fit i none j
  · intro c _ i v j
    split
    · exact h.aux c ‹_› i v j
    exact fit i v j

theorem expansion
    (l : S.Scope p) (h : s.Short p f x)
    (speed : S.clock.Native p (s.a.order false) w)
    (l' : S.Scope p') (h' : s.Short p' f x)
    (speed' : S.clock.Native p' (s.a.order false) w) (a b : ℕ) :
    ∃ (f' : Face) (y : Col → S.clock.Color) (k : ℕ) (q : ℚ),
      f ⊆ f' ∧ (∀ c ∈ f, y c = x c) ∧ s.Short p f' y ∧ s.Short p' f' y ∧
      (a,k) ∈ f' ∧ (b,k) ∈ f' ∧ y (a,k) = y (b,k) ∧
      0 < q ∧ ∀ i, S.clock.speed (y (a,k)) (.inl i) = q * w (.inl i) := by
  rcases le_total p.1 p'.1 with le|le
  · obtain ⟨f',y,k,q,sub,eq,short,m⟩ := expand l h speed a b
    exact ⟨f',y,k,q,sub,eq,short,short_mono short le,m⟩
  · obtain ⟨f',y,k,q,sub,eq,short,m⟩ := expand l' h' speed' a b
    exact ⟨f',y,k,q,sub,eq,short_mono short le,short,m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Storm
