module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.SectionCoordinates

/-!
# Flag vocabulary
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Function

/-- A short exact sequence, with section coordinates. -/
structure SplitSequence (X Q K : Type) [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] where
  i : K →+ X
  p : X →+ Q
  s : Q → X
  e : X ≃ Q × K
  spec : SectionChart i p s e

namespace SplitSequence

variable {X Q K Y R L : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
variable (U : SplitSequence X Q K) (V : SplitSequence Y R L)

theorem exists_for (i : K →+ X) (p : X →+ Q) (hi : Injective i) (he : Exact i p)
    (s : Q → X) (hs : ∀ q, p (s q) = q) :
    ∃ U : SplitSequence X Q K, U.i = i ∧ U.p = p ∧ U.s = s := by
  obtain ⟨e,h⟩ := SectionChart.exists_of_exact hi he hs
  exact ⟨⟨_,_,_,_,h⟩,rfl,rfl,rfl⟩

def pointed {e : X ≃ Q × K} (g : GoodChart e) : SplitSequence X Q K where
  i := g.incl
  p := g.proj
  s q := e.symm (q, 0)
  e := e
  spec := ⟨fun _ => rfl, g.split⟩

theorem injective : Injective U.i := U.spec.incl ▸ U.spec.good.injective

theorem surjective : Surjective U.p := U.spec.proj ▸ U.spec.good.surjective

theorem exact : Exact U.i U.p := by
  simpa only [U.spec.incl, U.spec.proj] using U.spec.good.exact

include U in
theorem alphabet [Digit] [Alphabet X] : Alphabet Q ∧ Alphabet K :=
  letI := Alphabet.of_equiv U.e
  ⟨Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_right ..),
   Alphabet.of_dvd (Y := Q × K) (by rw [Nat.card_prod]; exact dvd_mul_left ..)⟩

def zip : SplitSequence (X × Y) (Q × R) (K × L) where
  i := U.i.prodMap V.i
  p := U.p.prodMap V.p
  s := Prod.map U.s V.s
  e := zipChart U.e V.e
  spec := ⟨fun x => Prod.ext (U.spec.fst x.1) (V.spec.fst x.2),
    fun q k => Prod.ext (U.spec.back q.1 k.1) (V.spec.back q.2 k.2)⟩

structure Map (f : X → Y) (q : Q → R) (k : K → L) : Prop where
  qp x : V.p (f x) = q (U.p x)
  ik a : f (U.i a) = V.i (k a)

def Carries (f : X → Y) : Prop :=
  ∀ a, f (U.i a) ∈ Set.range V.i

theorem transfer (f : X →+ Y) (hf : U.Carries V f) :
    ∃ (q : Q →+ R) (k : K →+ L), U.Map V f q k := by
  have hker : U.p.ker ≤ (V.p.comp f).ker := by
    intro x hx
    obtain ⟨a,rfl⟩ := (U.exact _).mp hx
    exact (V.exact _).mpr (hf a)
  let t := (f.comp U.i).codRestrict V.i.range hf
  exact ⟨U.p.liftOfSurjective U.surjective ⟨V.p.comp f,hker⟩,
    (AddMonoidHom.ofInjective V.injective).symm.toAddMonoidHom.comp t,
    fun _ => Eq.symm (AddMonoidHom.liftOfRightInverse_comp_apply ..),
    fun _ => (AddMonoidHom.apply_ofInjective_symm V.injective (t _)).symm⟩

variable {U V} {f : X → Y} {q : Q → R} {k : K → L}

theorem Map.symm {f : X ≃+ Y} {q : Q ≃+ R} {k : K ≃+ L}
    (m : U.Map V f q k) : V.Map U f.symm q.symm k.symm :=
  ⟨fun y => q.injective (by rw [← m.qp, f.apply_symm_apply, q.apply_symm_apply]),
   fun a => f.injective (by rw [f.apply_symm_apply, m.ik, k.apply_symm_apply])⟩

theorem Map.tri {f : X →+ Y} (m : U.Map V f q k) :
    Triangular U.spec.based V.spec.based f q k :=
  U.spec.good.triangular V.spec.good f q k
    (by rw [U.spec.proj, V.spec.proj]; exact m.qp)
    (by rw [U.spec.incl, V.spec.incl]; exact m.ik)

theorem Map.inverses {g : Y → X} {r : R → Q} {l : L → K}
    (m : U.Map V f q k) (n : V.Map U g r l) (h : LeftInverse g f) :
    LeftInverse r q ∧ LeftInverse l k := by
  constructor
  · rintro b; obtain ⟨x,rfl⟩ := U.surjective b
    rw [← m.qp, ← n.qp, h]
  · intro a; apply U.injective; rw [← n.ik, ← m.ik, h]

variable (U V)

theorem transferIso (f : X ≃+ Y) (hf : U.Carries V f) (hg : V.Carries U f.symm) :
    ∃ (q : Q ≃+ R) (k : K ≃+ L), U.Map V f q k := by
  obtain ⟨q,k,m⟩ := U.transfer V f.toAddMonoidHom hf
  obtain ⟨r,l,n⟩ := V.transfer U f.symm.toAddMonoidHom hg
  obtain ⟨q₁,k₁⟩ := m.inverses n f.left_inv
  obtain ⟨q₂,k₂⟩ := n.inverses m f.right_inv
  exact ⟨⟨⟨q,r,q₁,q₂⟩,q.map_add⟩, ⟨⟨k,l,k₁,k₂⟩,k.map_add⟩, m⟩

/-- Compare also special cases in SnarlProof, Current.Glow, etc. -/
def shearAdd (f : X →+ Y) : X × Y ≃+ X × Y :=
  ⟨shear f, fun a b => Prod.ext rfl (by simp [add_sub_add_comm])⟩

theorem Map.shear {f : X →+ Y} {q : Q →+ R} {k : K →+ L}
    (m : U.Map V f q k) :
    (U.zip V).Map (U.zip V) (shearAdd f) (shearAdd q) (shearAdd k) where
  qp x := Prod.ext rfl ((map_sub V.p _ _).trans (congrArg (V.p x.2 - ·) (m.qp x.1)))
  ik a := Prod.ext rfl ((congrArg (V.i a.2 - ·) (m.ik a.1)).trans (map_sub V.i _ _).symm)

end SplitSequence

end OAI.NumberTheory.Transcendence.PeriodBounds
