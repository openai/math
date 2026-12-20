module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Tuner
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Slots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField

namespace Microscope

variable {K : Type} [Field K] {S : Scene} {A : Type 1} [CommRing A] [Algebra K A]
    {p : Action S K A} {V : AddSubgroup A}

lemma Stable.port_stable (h : Stable p V) (T : Tripods S) : (h.port T).Stable :=
  fun F U hu _ hx => stable_lift _ (fun _ => h F U hu) hx

lemma Stable.univ (h : Stable p V) (g : ∀ x, x ∈ V) (T : Tripods S) (x) : h.port T x := by
  induction x using seq_ind
  rw [h.seq_iff]
  exact Filter.Eventually.of_forall (fun _ => g _)

end Microscope

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

/-- A spectral ideal saturated for rationalization. -/
structure Channel where
  I : Ideal u.B
  stable (F : Frame S) U : IsCell U → ∀ x ∈ I, u.w.M.oe F U x ∈ I
  sat (n : ℕ) : 0 < n → ∀ x, n • x ∈ I → x ∈ I

namespace Channel

variable {u} (c d f : u.Channel)

lemma regular : Microscope.Stable u.spectrum (u.rational c.I) := by
  intro F U hu
  rintro _ ⟨n,hn,x,hx,e⟩
  exact ⟨n,hn,_,c.stable F U hu x hx, by rw [← map_nsmul,e,u.spectrum_inc]⟩

def port : u.R.Port := c.regular.port u.T

lemma all : c.port.All := c.regular.port_all _

lemma port_stable : c.port.Stable := c.regular.port_stable _

lemma full (h : c.I = ⊤) (x) : c.port x :=
  c.regular.univ (by rw [h]; exact u.rational_full) _ x

lemma mono (h : c.I ≤ d.I) : c.port ≤ d.port := by
  refine Microscope.Stable.mono _ c.regular d.regular ?_
  rintro _ ⟨n,hn,x,hx,e⟩
  exact ⟨n,hn,x,h hx,e⟩

lemma product (h : c.I * d.I ≤ f.I) : c.port.Product d.port f.port :=
  Microscope.Stable.product _ c.regular d.regular f.regular (fun _ hx _ hy =>
    u.rational_product h hx hy)

lemma ideal : c.port.Ideal :=
  Microscope.Stable.ideal _ c.regular (fun _ hx y =>
    u.rational_product Ideal.mul_le_left hx (u.rational_full y))

lemma at_embed (x) : c.port (u.embed x) ↔ x ∈ c.I :=
  (c.regular.embed_iff _).trans (u.rational_inc c.sat x)

lemma at_hear (F : Frame S) (U : Set F.M) (x : α → 𝓞 K) :
    c.port (u.R.p.e F U (u.hear x)) ↔ u.recd F U x ∈ c.I := by
  rw [e_hear]
  exact c.at_embed _

lemma on_iff (x : α → 𝓞 K) :
    c.port.On (u.hear x) ↔ ∀ F U, IsCell U → PosBand U → u.recd F U x ∈ c.I := by
  rw [c.port_stable.on_iff]
  exact forall_congr' fun F => forall_congr' fun U =>
    forall_congr' fun _ => forall_congr' fun _ => c.at_hear F U x

end Channel
end Radio

end OAI.NumberTheory.RankCircuits.Sharp
