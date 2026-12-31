module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Families
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col

/-! Sampling a finite set of coordinates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle
open scoped Ac

namespace Tape

variable {C : Ac} [Abel C] {ι : Type*} {X A : C} (T : Tape ι X)
variable {I : Type} [Fintype I] (p : Pack X A I) (s : I → ι)

/-- Sampling morphism at the chosen coordinates. -/
def scan := p.lift (fun i => T.val (s i))

@[simp] lemma scan_proj (i) : T.scan p s ≫ₐ p.proj i = T.val (s i) :=
  p.lift_proj ..

def sample : Sb A := (T.scan p s).range

@[simp] lemma proj_scan (x i) :
    p.proj i (T.scan p s x) = T.read x (s i) := by
  rw [← Mor.seq_apply, scan_proj]; rfl

lemma pack_ext {x y} (h : ∀ i, p.proj i x = p.proj i y) : x = y := by
  rw [← Mor.aid_apply x, ← Mor.aid_apply y, ← p.total]
  simp only [Mor.sum_apply, Mor.seq_apply, h]

lemma mem_sample {x} : x ∈ T.sample p s ↔ ∃ f ∈ T, ∀ i, f (s i) = p.proj i x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, T.read_mem y, by simp⟩
  · rintro ⟨_, ⟨y,rfl⟩,hy⟩
    exact ⟨y,pack_ext p (by simpa)⟩

variable {T}

lemma sample_mono {U : Tape ι X} (h : T ≤ U) :
    T.sample p s ≤ U.sample p s := by
  intro x hx
  obtain ⟨f,hf,e⟩ := (T.mem_sample ..).mp hx
  exact (U.mem_sample ..).mpr ⟨f,h hf,e⟩

variable {s}

def Reads (T : Tape ι X) (s : I → ι) :=
  ∀ f ∈ T, (∀ i, f (s i) = 0) → f = 0

omit [Fintype I] in
lemma Reads.smaller (h : T.Reads s) {U : Tape ι X} (hle : U ≤ T) :
    U.Reads s := fun _ hf => h _ (hle hf)

lemma Reads.scan (h : T.Reads s) : (T.scan p s).Monic := by
  intro x y e
  exact T.read_injective (sub_eq_zero.mp (h _ (T.sub_mem (read_mem ..) (read_mem ..)) (by
    intro i; rw [Pi.sub_apply, ← T.proj_scan p, ← T.proj_scan p, e, sub_self])))

lemma Reads.rk [Measured C] (h : T.Reads s) : rk (T.sample p s) = T.mass :=
  (len C).rk_monic (h.scan p)


end Tape


variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

lemma Tape.Reads.bijective {σ I : Type} [Fintype I] {s : I → σ} {T : Tape σ X}
    (h : T.Reads s) (hm : T.mass = Fintype.card I * len C X) :
    Function.Bijective (fun x i => T.val (s i) x) := by
  let p := Pack.biproPack X I
  have he : (T.scan p s).Epic := (len_faithful C).epic_of_rk (by
    rw [(len C).rk_monic (h.scan p),(len C).apply_bipro]
    simpa [Tape.mass] using hm)
  have hb := (bipro.elEquiv _).bijective.comp
    (show Function.Bijective (T.scan p s).act from ⟨h.scan p,he⟩)
  convert hb using 1
  exact funext fun x => funext fun i => (T.proj_scan p s x i).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
