module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
public import OAI.NumberTheory.Transcendence.ACF.Poly
public import OAI.NumberTheory.Transcendence.ACF.Transfer

/-! # Symbolic rules for models, covers, cocharacters

Most are framed over a general symbolic commutative ring, which
includes `w.K` for a world. Use `[Logic]`, tactic `acf_eff` and
hypotheses `arity Γ`, `finData n` as usual.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open ACF Effective Matrix Groups

local macro "BLOCK " w:ident n:ident r:ident ", " b:term : term =>
  `(ALL ($w:ident : World) ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n]
    ($r:ident : Type) [CommRing $r] [SRep $w $r],
    finData $n ⟶ₑ ringSym $w $r ⟶ₑ $b)

@[effect] lemma sd_glEntries :
    Can (BLOCK w n R, mapper w (fun x : GL n R => glEntries x)) := by
  eff_intro' w n R Γ x
  acf_rep
  eff_intro i
  acf_via if i.1 then (x⁻¹).val i.2.1 i.2.2 else x.val i.2.1 i.2.2
  · acf_eff
  · rcases i with ⟨_ | _, i, j⟩ <;> rfl

variable [Logic]

@[effect] lemma sd_makeUnit :
    Can (ALL (w : World) (R : Type) [SRep w R] [Monoid R],
      mulSym w R ⟶ₑ branch w R ⟶ₑ equality w R ⟶ₑ mapper₂ w (@makeUnit R _)) :=
  ArithRules.mapper_asUnit

@[effect] lemma sd_gl :
    Can (ALL (w : World) (n : Type) [DecidableEq n] [Fintype n] [ERep n],
      finData n ⟶ₑ INPUT x : GL n qbar, constSym w (w.gl x)) := by
  unfold World.gl
  acf_eff

@[effect] lemma Model.sd_pts :
    Can (BLOCK w n R, equality w R ⟶ₑ INPUT G : Model n, constSym w (G.pts R)) := by
  unfold pts
  acf_eff

@[effect] lemma Model.sd_isGroup :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ present w R ⟶ₑ
      INPUT G : Model n, constSym w (G.IsGroup R)) := by
  eff_intro' w n R G Γ
  acf_via 1 ∈ G.pts R ∧
    (∀ x y, x ∈ G.pts R → y ∈ G.pts R → x * y ∈ G.pts R) ∧
    ∀ x, x ∈ G.pts R → x⁻¹ ∈ G.pts R
  · acf_eff
  · exact propext ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩, fun h => ⟨h.one_mem,@h.mul_mem,@h.inv_mem⟩⟩

namespace Cover

@[effect] lemma sd_mapsTo :
    Can (BLOCK w n R,
      equality w R ⟶ₑ ALL G : Model n, INPUT c : Cover G,
      mapper₂ w (fun y (x : GL n R) => c.MapsTo y x)) := by
  eff_intro' w n R G c Γ y x
  acf_via x.val = y.val.submatrix c.loc c.loc ∧
    (x⁻¹).val = (y⁻¹).val.submatrix c.loc c.loc
  · acf_eff
  · exact propext ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.val,h.inv⟩⟩

@[effect] lemma sd_q :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ ALL G : Model n, INPUT c : Cover G,
      mapper w (fun y : GL (Fin c.m) R => c.q y)) := by
  eff_intro' w n R G c Γ y
  beta_reduce
  acf_via makeUnit (y.val.submatrix c.loc c.loc) ((y⁻¹).val.submatrix c.loc c.loc)
  · acf_eff
  · by_cases h : ∃ x, c.MapsTo y x
    · obtain ⟨x,hx⟩ := h
      rw [hx.q_eq, ← hx.val, ← hx.inv, makeUnit_val]
    rw [q, dite_eq_right h]
    unfold makeUnit
    split
    · exfalso
      rename_i e
      exact h ⟨⟨_,_,e.1,e.2⟩,rfl,rfl⟩
    · rfl

@[effect] lemma sd_Z :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ ALL G : Model n, INPUT c : Cover G,
      constSym w (c.Z R)) := by
  unfold Z
  acf_eff

@[effect] lemma sd_star :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ present w R ⟶ₑ ALL G : Model n, INPUT c : Cover G,
      constSym w (c.star R)) := by
  eff_intro' w n R G c Γ
  eff_change sd Γ {x | ∃ y ∈ c.H.pts R, c.q y = x}
  acf_eff

@[effect] lemma sd_isHom :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ present w R ⟶ₑ
      INPUT (G : Model n) (c : Cover G), constSym w (c.IsHom R)) := by
  eff_intro' w n R G c Γ
  acf_via c.H.IsGroup R ∧ G.IsGroup R ∧
    (∀ y ∈ c.H.pts R, c.MapsTo y (c.q y)) ∧
    (∀ y ∈ c.H.pts R, c.q y ∈ G.pts R) ∧
    ∀ y z, y ∈ c.H.pts R → z ∈ c.H.pts R → c.q (y*z) = c.q y * c.q z
  · acf_eff
  · exact propext ⟨by rintro ⟨a,b,d,e,f⟩; exact ⟨a,b,d,e,f⟩,
      fun h => ⟨h.source,h.target,@h.mapsTo,@h.q_mem,@h.q_mul⟩⟩

end Cover

/-! ## Cocharacters and interpretation maps -/

section
omit [Logic]

@[effect] lemma sd_weightDiag :
    Can (BLOCK w n R, mapper₂ w (fun (v : n → ℤ) (x : Rˣ) => weightDiag v x)) := by
  eff_intro' w n R Γ v x
  acf_rep
  rw [← map_inv, weightDiag_val, weightDiag_val]
  acf_eff

@[effect] lemma Cochar.sd_hom :
    Can (BLOCK w n R, mapper₂ w (fun (μ : Cochar n R) x => μ.hom x)) := by
  eff_intro' w n R Γ μ x
  simp only [hom, weightedBasisHom_apply]
  acf_eff

@[effect] lemma Cochar.sd_conj :
    Can (BLOCK w n R, mapper₂ w (fun (g : GL n R) (μ : Cochar n R) => μ.conj g)) := by
  unfold conj
  acf_eff

@[effect] lemma sd_GL_map :
    Can (ALL (w : World) (n : Type) [DecidableEq n] [Fintype n] [ERep n]
        (R : Type) [CommRing R] [SRep w R] (S : Type) [CommRing S] [SRep w S]
        (Γ : Scene w) (f : R →+* S) (g : GL n R),
      (ALL r, sd Γ r ⟶ₑ sd Γ (f r)) ⟶ₑ sd Γ g ⟶ₑ
      sd Γ (GeneralLinearGroup.map f g)) := by
  eff_intro' w n R S Γ f g
  eff_change sd Γ (g.val.map f) ∧ₑ sd Γ (g.inv.map f)
  acf_eff

@[effect low] lemma sd_GL_map_static :
    Can (ALL (w : World) (n : Type) [DecidableEq n] [Fintype n] [ERep n]
        (R : Type) [CommRing R] [ERep R] (S : Type) [CommRing S] [SRep w S]
        (Γ : Scene w) (f : R →+* S),
      (INPUT r, sd Γ (f r)) ⟶ₑ INPUT g : GL n R, sd Γ (GeneralLinearGroup.map f g)) := by
  eff_intro' w n R S Γ f g
  eff_change sd Γ (g.val.map f) ∧ₑ sd Γ (g.inv.map f)
  acf_eff

@[effect] lemma Cochar.sd_map :
    Can (ALL (w : World) (n : Type) [DecidableEq n] [Fintype n] [ERep n]
        (R : Type) [CommRing R] [SRep w R] (S : Type) [CommRing S] [SRep w S]
        (Γ : Scene w) (f : R →+* S) (μ : Cochar n R),
      (ALL r, sd Γ r ⟶ₑ sd Γ (f r)) ⟶ₑ sd Γ μ ⟶ₑ sd Γ (μ.map f)) := by
  unfold map
  acf_eff

@[effect 0] lemma sd_intFun :
    Can (ALL (w : World) (n : Type) [ERep n] (Γ : Scene w),
      INPUT f : n → ℤ, sd Γ f) := by
  eff_intro' w n Γ f
  acf_rep
  acf_eff

@[effect low] lemma Cochar.sd_map_static :
    Can (ALL (w : World) (n : Type) [DecidableEq n] [Fintype n] [ERep n]
        (R : Type) [CommRing R] [ERep R] (S : Type) [CommRing S] [SRep w S]
        (Γ : Scene w) (f : R →+* S),
      (INPUT r, sd Γ (f r)) ⟶ₑ INPUT μ : Cochar n R, sd Γ (μ.map f)) := by
  unfold map
  acf_eff

end

@[effect] lemma sd_complex_algebraMap :
    Can (ALL Γ : Scene World.complex, INPUT r, sd Γ (algebraMap qbar ℂ r)) := by
  eff_intro' Γ r
  eff_change sd Γ (World.complex.ι r)
  acf_eff

@[effect] lemma sd_complex_qbar :
    Can (ALL Γ : Scene World.complex, INPUT r : qbar, sd Γ r.val) :=
  sd_complex_algebraMap

@[effect 0] lemma sd_alg_qbar :
    Can (ALL Γ : Scene World.alg, INPUT r : qbar, sd Γ r) := by
  eff_intro' Γ r
  eff_change sd Γ (World.alg.ι r)
  acf_eff

example : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    INPUT μ : Cochar n qbar, constSym World.complex (μ.base ℂ)) := by acf_eff

/-! ## Some other generic rules -/

namespace SetRules

@[effect] lemma sd_univ :
    Can (ALL (w : World) (X : Type) [SRep w X], constSym w (Set.univ : Set X)) := by
  eff_intro' w X Γ
  eff_change sd Γ {_x : X | True}
  acf_eff

@[effect] lemma sd_eq :
    Can (ALL (w : World) (X : Type) [SRep w X],
      present w X ⟶ₑ equality w (Set X)) := by
  eff_intro' w X Γ s t
  rw [Set.ext_iff]
  acf_eff

@[effect] lemma sd_subset :
    Can (ALL (w : World) (X : Type) [SRep w X],
      present w X ⟶ₑ mapper₂ w (fun s t : Set X => s ⊆ t)) := by
  eff_intro' w X Γ s t
  eff_change sd Γ (∀ x, x ∈ s → x ∈ t)
  acf_eff

local macro "MAP " w:ident x:ident y:ident g:ident f:ident ", " b:term : term =>
  `(ALL ($w:ident : World) ($x:ident $y:ident : Type) [SRep $w $x] [SRep $w $y]
    ($g:ident : Scene $w) ($f:ident : $x → $y),
    sym $g $f ⟶ₑ $b)

@[effect] lemma sd_image :
    Can (MAP w X Y Γ f, ALL s : Set X,
      present w X ⟶ₑ equality w Y ⟶ₑ sd Γ s ⟶ₑ sd Γ (f '' s)) := by
  eff_intro' w X Y Γ f +h s
  eff_have _ := sym_prefix w X Y Γ f
  · eff_apply h
  eff_change sd Γ {y | ∃ x ∈ s, f x = y}
  acf_eff

omit [Logic] in
@[effect] lemma sd_preimage :
    Can (MAP w X Y Γ f, ALL t : Set Y,
      sd Γ t ⟶ₑ sd Γ (f ⁻¹' t)) := by
  eff_intro' w X Y Γ f t
  eff_change sd Γ {x | f x ∈ t}
  acf_eff

@[effect] lemma sd_range :
    Can (MAP w X Y Γ f, present w X ⟶ₑ equality w Y ⟶ₑ sd Γ (Set.range f)) := by
  eff_intro' w X Y Γ f +h
  eff_have _ := sym_prefix w X Y Γ f
  · eff_apply h
  eff_change sd Γ {y | ∃ x, f x = y}
  acf_eff

@[effect 1200] lemma sd_range_static :
    Can (ALL (w : World) (I X : Type) [ERep I] [SRep w X] (Γ : Scene w) (f : I → X),
      listAll I ⟶ₑ equality w X ⟶ₑ sd Γ f ⟶ₑ sd Γ (Set.range f)) := by
  eff_intro' w I X Γ f
  eff_change sd Γ {x | ∃ i, f i = x}
  acf_eff

@[effect] lemma sd_surjOn :
    Can (MAP w X Y Γ f, ALL s t,
      present w X ⟶ₑ present w Y ⟶ₑ equality w Y ⟶ₑ arity Γ ⟶ₑ
      sd Γ s ⟶ₑ sd Γ t ⟶ₑ sd Γ (Set.SurjOn f s t)) := by
  unfold Set.SurjOn
  acf_eff

@[effect] lemma sd_mapsTo :
    Can (MAP w X Y Γ f, ALL s t,
      present w X ⟶ₑ arity Γ ⟶ₑ sd Γ s ⟶ₑ sd Γ t ⟶ₑ sd Γ (Set.MapsTo f s t)) := by
  eff_intro' w X Y Γ f s t
  eff_change sd Γ (∀ x ∈ s, f x ∈ t)
  acf_eff

@[effect] lemma sd_nonempty :
    Can (ALL (w : World) (X : Type) [SRep w X],
      present w X ⟶ₑ mapper w (fun s : Set X => s.Nonempty)) := by
  unfold Set.Nonempty
  acf_eff

@[effect] lemma sd_injective :
    Can (MAP w X Y Γ f,
      present w X ⟶ₑ equality w X ⟶ₑ equality w Y ⟶ₑ arity Γ ⟶ₑ
      sd Γ (Function.Injective f)) := by
  eff_intro' w X Y Γ f +h
  eff_have _ := sym_prefix w X Y Γ f
  · eff_apply h
  eff_change sd Γ (∀ x y, f x = f y → x = y)
  acf_eff

@[effect 1200] lemma sd_injective_static :
    Can (ALL (w : World) (I X : Type) [ERep I] [SRep w X],
      finData I ⟶ₑ equality w X ⟶ₑ mapper w (fun f : I → X => Function.Injective f)) := by
  eff_intro' w I X Γ f
  eff_change sd Γ (∀ x y, f x = f y → x = y)
  acf_eff

@[effect] lemma sd_encard :
    Can (ALL (w : World) (X : Type) [SRep w X],
      present w X ⟶ₑ equality w X ⟶ₑ INPUT n : ℕ,
      mapper w (fun s : Set X => s.encard = n)) := by
  eff_intro' w X n Γ s
  acf_via ∃ f : Fin n → X, Function.Injective f ∧ Set.range f = s
  · acf_eff
  · beta_reduce
    apply propext
    constructor
    · rintro ⟨f,hf,rfl⟩
      unfold Set.encard
      rw [← ENat.card_congr (Equiv.ofInjective f hf)]
      simp
    · intro h
      let := (Set.finite_of_encard_eq_coe h).fintype
      rw [Set.encard, ENat.card_eq_coe_fintype_card, Nat.cast_inj] at h
      let e := (Fintype.equivFinOfCardEq h).symm
      exact ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, by simp⟩

end SetRules

omit [Logic] in
@[effect] lemma sd_commute :
    Can (ALL (w : World) (R : Type) [SRep w R] [Mul R],
      equality w R ⟶ₑ mapper₂ w (fun x y : R => x * y) ⟶ₑ
      mapper₂ w (fun x y : R => Commute x y)) := by
  eff_intro' w R Γ x y
  eff_change sd Γ (x*y = y*x)
  acf_eff

/-- A definable replacement for the isogeny condition:
also specify the size of the kernel. -/
def Cover.IsoSize {n : Type} [DecidableEq n] [Fintype n] {G : Model n}
    (c : Cover G) (R : Type) [CommRing R] (k : ℕ) : Prop :=
  c.Isogeny R ∧ (c.Z R).ncard = k

@[effect] lemma Cover.sd_isoSize :
    Can (BLOCK w n R,
      equality w R ⟶ₑ branch w R ⟶ₑ present w R ⟶ₑ
      INPUT (G : Model n) (c : Cover G) (k : ℕ), constSym w (c.IsoSize R k)) := by
  eff_intro' w n R G c k Γ
  acf_via c.IsHom R ∧ Set.SurjOn c.q (c.H.pts R) (G.pts R) ∧ (c.Z R).encard = k ∧
    ∀ z y, z ∈ c.Z R → y ∈ c.H.pts R → Commute z y
  · acf_eff
  · apply propext
    constructor
    · rintro ⟨a,b,e,f⟩
      exact ⟨⟨a,b,Set.finite_of_encard_eq_coe e,f⟩, by simp [Set.ncard,e]⟩
    · rintro ⟨h,rfl⟩
      exact ⟨h.toIsHom,h.surj,h.finite.encard_eq_coe,@h.central⟩

/-!
### Example: `Transfer` in an algorithm

Don't put `Transfer.decide` into the automation database;
it degrades performance (tries costly symbolic description at
every proposition). Instead use `eff_apply`.

The `desc` tasks work even if the condition is specialized,
e.g. to ℂ. To also transfer use `describe`.

For purely non-effective transfer, if needed, see
Eff.Nonuniform. To supply a finite representation
`obtain ⟨_,h⟩ := exists_rep_finData n`. Every fixed
object of enumerable type is effective
(`Can.of_enumerate`).
-/

example [Transfer] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT G : Model n, getE (G.IsGroup ℂ)) := by
  eff_intro' n G
  eff_apply Transfer.decide
  acf_eff

example [Transfer] : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT (G : Model n) (_ : G.IsGroup ℂ),
    FIND b : ℕ, G.IsGroup qbar ∧
      ∀ p : Nat.Primes, b < p.val → ∀ ι, G.IsGroup (World.residue p ι).K) := by
  eff_intro' n G h
  let P (w : World) := G.IsGroup w.K
  eff_have hp : describe P
  · acf_eff
  eff_obtain b hb := Transfer.spread P
  · eff_apply hp
  eff_use b
  · eff
  · exact ⟨(Transfer.alg P hp.can).mp h, fun p bp ι => (hb p bp ι).mp h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J
