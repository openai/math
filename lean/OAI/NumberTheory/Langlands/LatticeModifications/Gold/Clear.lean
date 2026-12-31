module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-! # Uniform root visibility across donor choices -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open MGL FieldSetup Wall Plaque
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

variable [HaveLocale]

private def key (l : S.Scope p) (j : l.J) (k : awayK S.n F p S.b) :=
  insertPrime (l.localize j) * k.val

private lemma key_inj {j i : l.J} {k n} (e : key l j k = key l i n) : j = i ∧ k = n := by
  unfold key at e
  have ij := congrArg (primePart p) e
  rw [map_mul,map_mul,primePart_insertPrime,primePart_insertPrime,
    show primePart p k.val = 1 from k.property.2,
    show primePart p n.val = 1 from n.property.2,mul_one,mul_one] at ij
  obtain rfl := l.localize_homeo.injective ij
  exact ⟨rfl, Subtype.ext (mul_left_cancel e)⟩

private lemma key_mem {j : l.J} (h : j ∈ box l) (k) :
    key l j k ∈ S.b :=
  mul_mem (l.insert_mem j h) k.property.1

private lemma key_surj (l : S.Scope p) {r} (h : r ∈ S.b) :
    ∃ j ∈ box l, ∃ k, key l j k = r := by
  obtain ⟨j,e⟩ := l.localize_homeo.surjective (primePart p r)
  have hj : j ∈ box l := (l.localize_mem _).mp (by
    rw [e]; exact l.b_good.max h)
  refine ⟨j,hj, ⟨_,S.b.mul_mem (S.b.inv_mem (l.insert_mem _ hj)) h, ?_⟩, mul_inv_cancel_left _ _⟩
  change primePart p _ = 1
  rw [map_mul,map_inv,primePart_insertPrime,e,inv_mul_cancel]

omit [HaveLocale] in
private lemma view (l : S.Scope p) (d g j k) :
    letI := l.action
    l.geometry.view d (g,j,k) = (key l j k)⁻¹ • (Offset.adel g)⁻¹ • d := by
  let := l.action
  erw [key,mul_inv_rev,mul_smul]; rfl

private lemma move_sees {q : Nat.Primes} (n : S.Scope q) {A V}
    (h : letI := l.action; Duty.Sees l.geometry (box l) A V) :
    letI := n.action; Duty.Sees n.geometry (box n) A V := by
  let := l.action
  let := n.action
  rintro d hd ⟨g,i,k⟩ hx ⟨g',i',k'⟩ hy e
  rw [view,view] at e
  obtain ⟨j,hj,b,eb⟩ := key_surj l (key_mem hx.2.1 k)
  obtain ⟨j',hj',b',eb'⟩ := key_surj l (key_mem hy.2.1 k')
  erw [← eb,← eb',← view,← view] at e
  have eq := h _ hd ⟨hx.1,hj,trivial⟩ ⟨hy.1,hj',trivial⟩ e
  obtain ⟨rfl,rfl,rfl⟩ : g = g' ∧ j = j' ∧ b = b' := by cases eq; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := key_inj (eb.symm.trans eb')
  rfl

theorem uniform_sees {A : Set (Label S)} (hA : IsCompact A) :
    ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ {p} (l : S.Scope p),
      letI := l.action; Duty.Sees l.geometry (box l) A V := by
  by_cases h : ∃ p, Nonempty (S.Scope p)
  · obtain ⟨p,⟨l⟩⟩ := h
    let := l.action
    obtain ⟨V,v,i⟩ := l.geometry_OK.uniform_reads (K := box l) J.Valid.co.isCompact hA
    exact ⟨V,v,fun n => move_sees (l := l) n i⟩
  · exact ⟨univ,univ_mem,fun n => (h ⟨_,⟨n⟩⟩).elim⟩

theorem uniform_clear {A : Set (Label S)} (hA : IsCompact (closure A)) :
    ∃ V ∈ 𝓝 (1 : Offset S.n F), ∀ {p} (l : S.Scope p) (Ω : Worth.Mask S),
      (Ω : Set (Offset S.n F)) ⊆ V → Clear l A Ω := by
  obtain ⟨V,v,h⟩ := uniform_sees hA
  refine ⟨V,v,?_⟩
  intro p l Ω s d hd x hx y hy
  let := l.action
  exact h l d hd ⟨s hx.1,hx.2⟩ ⟨s hy.1,hy.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
