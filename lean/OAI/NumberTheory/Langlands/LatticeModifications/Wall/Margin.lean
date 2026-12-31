module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.ReedPen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait.ClipTag

/-!
# Linear combination through a clip

Test membership in a finite-span ideal modulo the tags, and hence
modulo the larger margin ideal. A linear combination modulo this
margin ideal transforms compatibly upon peeled reduction through
the clip. In particular, the leading sections transform linearly
even one power past a common factor (including on the exceptional
fiber).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.WittVector (teichmuller)
open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A B : R.Alg} {T : Trait S}
  {n : ℕ+} {l : ℕ∞}
variable {ι : Type} [Fintype ι]

lemma Trait.Clips.agree_teich (h : T.Clips n)
    {D : Type} [CommRing D] [Algebra R.k D] (t : D) (i j) :
    teichmuller R.p (t ^ ((n : ℕ)+1)) ∣
      teichmuller R.p (T.eval t i) - teichmuller R.p (T.eval t j) := by
  rcases h with h | h
  · rw [h.eval t i j,sub_self]; exact dvd_zero _
  · exact dvd_sub (map_dvd _ (h.dvd t i)) (map_dvd _ (h.dvd t j))

namespace Shape.Center

variable (c : S.Center)

abbrev error (R : Roster) (n : ℕ+) (l : ℕ∞) {A : R.Alg} (t : R.Coord A) : R.Jet l A :=
  JetRing.of (teichmuller R.p (t ^ ((n : ℕ)+1)))

def margin (T : Trait S) (n : ℕ+) (l : ℕ∞) (t : R.Coord A) :=
  Ideal.span {R.tag l (c.tau T t),error R n l t}


lemma tags_mem_margin (h : T.Clips n) (t : R.Coord A) (i : S.Panel) :
    S.tags l (T.input.app t) i ∈ c.margin T n l t := by
  have h₂ : error R n l t ∣ S.tags l (T.input.app t) i - R.tag l (c.tau T t) := by
    rw [tags, Ground.tag,Ground.tag, ← map_sub,sub_sub_sub_cancel_left]
    exact map_dvd _ (h.agree_teich t c.peg i)
  rw [← sub_add_cancel (S.tags l (T.input.app t) i) (R.tag l (c.tau T t))]
  refine Ideal.add_mem _ ?_ (Ideal.subset_span (Set.mem_insert ..))
  exact Ideal.mem_of_dvd _ h₂ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

lemma map_margin (t : R.Coord A) (f : A ⟶ B) {x} (hx : x ∈ c.margin T n l t) :
    R.jetMap l f x ∈ c.margin T n l (core.map R.p f t) := by
  suffices c.margin T n l t ≤ (c.margin T n l (core.map R.p f t)).comap (R.jetMap l f) from
    this hx
  rw [margin, Ideal.span_le]
  rintro _ (rfl|h)
  · rw [SetLike.mem_coe,Ideal.mem_comap,R.map_tag]
    simp only [c.tau_map,margin]
    exact Ideal.subset_span (Set.mem_insert ..)
  · cases h
    rw [SetLike.mem_coe,Ideal.mem_comap,error,Ground.jetMap,JetRing.map_of,
      WittVector.map_teichmuller,map_pow]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)


/-- A criterion for obtaining a combination modulo margin. -/
lemma enclose (h : T.Clips n) (t : R.Coord A) (y : R.Jet l A)
    (x : ι → R.Jet l A)
    (hc : ∀ {D : Type} [CommRing D] (f : R.Jet l A →+* D),
      (∀ i, f (S.tags l (T.input.app t) i) = 0) → (∀ i, f (x i) = 0) → f y = 0) :
    ∃ m : ι → R.Jet l A, y - ∑ i, m i * x i ∈ c.margin T n l t := by
  let I := c.margin T n l t ⊔ Ideal.span (Set.range x)
  have hy : y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    (hc (Ideal.Quotient.mk I)
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_left (c.tags_mem_margin h t i)))
      (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩))))
  obtain ⟨z,hz,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨m,e⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hu
  simp only [smul_eq_mul] at e
  exact ⟨m, by rwa [e,add_sub_cancel_right]⟩



lemma nib_margin (t d : R.Coord A) (hd : d ∣ t ^ (n : ℕ))
    (pos : 0 < l) (sz : ((R.p^(n : ℕ) + 1 : ℕ) : ℕ∞) ≤ l)
    {y : R.Jet l A} {x m : ι → R.Jet l A}
    (he : y - ∑ i, m i * x i ∈ c.margin T n l t)
    (hx : ∀ i, d ∣ JetRing.nib (c.tau T t) n (x i)) :
    t*d ∣ JetRing.nib (c.tau T t) n y -
      ∑ i, JetRing.residue pos (m i) * JetRing.nib (c.tau T t) n (x i) := by
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp he
  let z := JetRing.of (p := R.p) (l := l) (teichmuller R.p (t ^ (n : ℕ)))
  let v : Option ι → R.Jet l A := fun j => j.elim z x
  let s := JetRing.of (l := l) (teichmuller R.p t)
  let f : Option ι → R.Jet l A := fun j => j.elim (b*s) m
  have pow := hd.trans (c.shot_tau T n t)

  have hz : d ∣ JetRing.nib (c.tau T t) n z := by
    obtain ⟨r,hr⟩ := JetRing.nib_stitch (c.shot_tau T n t) pos sz
      (show z = _ * 0 + z * 1 from by simp)
    rw [hr]
    exact dvd_mul_of_dvd_left hd _
  have eq : y = R.tag l (c.tau T t) * a + ∑ j, f j * v j := by
    simp only [Fintype.sum_option,f,v,Option.elim_some,Option.elim_none,← add_assoc]
    rw [mul_comm _ a,mul_assoc b,show s*z = error R n l t from by
      simp [error,s,z,pow_succ']]
    rw [he,sub_add_cancel]
  have ee := dvd_trans (mul_dvd_mul_right (c.dvd_tau T t) d)
    (JetRing.nib_comb pow pos sz eq (by rintro (_|i); exact hz; exact hx i))
  have es : JetRing.residue pos s = t := by simp [s,JetRing.residue_of]
  simp only [Fintype.sum_option,f,v,Option.elim_some,Option.elim_none,map_mul,es] at ee
  rw [add_comm, ← sub_sub] at ee
  exact (dvd_sub_left (mul_dvd_mul (dvd_mul_left ..) hz)).mp ee

end Shape.Center
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
