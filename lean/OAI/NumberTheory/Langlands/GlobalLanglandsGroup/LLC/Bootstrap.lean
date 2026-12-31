module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocalConverse
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pre
public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.Correction

/-! Bootstrapping local reciprocity from existence at a set of representatives. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC

open RepresentationTheory.Langlands

open BZ FiniteRS

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]
  [LocalReciprocity] [Theory] [AllClassification] [ScRec.AllFormal]

section
variable [GK.Theory] [Mirabolic.Theory] [Mirabolic.EmbeddingTheory] [HasNonarchAdmissibility]

theorem canonical
    (he : ∀ ψ : AddCharacter K, ψ ≠ 1 → ∃ d, IsWeilEpsilon ψ d)
    {r : ScRec K} (hr : r.Good) : Canonical K where
  epsilon hψ := by
    obtain ⟨_,h⟩ := he _ hψ
    exact ⟨_,h,fun _ h' => h'.unique h⟩
  sc := by
    have h := stdCharacter_ne_one K
    exact ⟨r,hr,fun _ h' => h'.unique hr h (localConverse h)⟩

theorem transport [LocalTate] [PairTheory] (e : ContinuousRingEquiv K L)
    (h : Canonical K) : Canonical L := by
  let p := Passage.of e
  obtain ⟨r,hr⟩ := h.sc.exists
  obtain ⟨s,hs,-⟩ := Transport.transport p (fun _ => h.isWeilEpsilon) r hr
  apply canonical _ hs
  intro φ hφ
  obtain ⟨ψ,rfl⟩ := (AddCharacter.transport_bijective p.e).2 φ
  exact ⟨_,(h.isWeilEpsilon (by simpa using hφ)).induced p.f p.cont (p.trace ψ)⟩

end

theorem reciprocity [LocalTate] [PairTheory]
    (h : ∀ (F : Type) [NontriviallyNormedField F] [LocalFld F] [IsUltrametricDist F],
      Canonical F) :
    LocalReciprocityGL where
  canonical := h
  isRec F _ _ _ := by
    obtain ⟨r,hr⟩ := (h F).sc.exists
    rw [(h F).localRec_eq hr]
    exact ScRec.Formal.isRec r
  epsilon {F} _ _ _ _ hψ π τ := by
    obtain ⟨r,hr⟩ := (h F).sc.exists
    rw [(h F).localRec_eq hr]
    have he := (h F).isWeilEpsilon hψ
    exact r.epsilon hr hψ he (he.twist hψ) π τ
  induction_dim_zero f hf _ hψ _ ht _ _ hd :=
    ((h _).isWeilEpsilon hψ).ind
      ((h _).isWeilEpsilon (Line.Trace.ne_one ht hf hψ)) f hf ht hd
  transport {F F'} _ _ _ _ _ _ e f _ eq π := by
    let p : Passage F F' := ⟨e,f,RingHom.ext (fun x => (eq x).symm)⟩
    obtain ⟨r,hr⟩ := (h F).sc.exists
    obtain ⟨s,hs,a⟩ := Transport.transport p (fun _ => (h F).isWeilEpsilon) r hr
    rw [(h F).localRec_eq hr,(h F').localRec_eq hs]
    exact a π

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLC
