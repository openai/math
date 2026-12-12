module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbArrow

/-!
# Torsors from 1-cocycles

For an abelian sheaf, a 1-cocycle in discontinuous cochains twists the
coaction structure by translation. The resulting sheaf of sets is a torsor;
its global sections are precisely primitives for the cocycle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Site

variable {S : Site}

namespace Site.G

lemma map_add_family {A : S.pt → Type*} {B : S.pt → Type*} [(p : S.pt) → Add (B p)]
    (f : ∀ p, A p → B p) (v : ∀ p, B p) {p} (a : G A p) :
    G.map (fun q x => f q x + v q) a = G.map f a + G.global v p := by
  induction a using G.inductionOn with
  | _ U s x =>
    rw [G.map_germ, G.map_germ, G.global_eq_germ _ x, ← G.germ_add]

end Site.G

namespace AbSh

variable (A : AbSh S)

lemma dup_of_δ1 (k : A.D1) (hk : A.δ1 k = 0) (p) :
    (k p).dup = G.map A.sheets.coact (k p) + G.global k p := by
  have h := congrFun hk p
  rw [δ1_apply, Pi.zero_apply, sub_add_eq_add_sub, sub_eq_zero] at h
  exact h.symm.trans (add_comm ..)

lemma extract_of_δ1 (k : A.D1) (hk : A.δ1 k = 0) (p) :
    (k p).extract = 0 := by
  have h := congrArg G.extract (A.dup_of_δ1 k hk p)
  rw [G.extract_dup, G.extract_add, G.extract_map, G.extract_global] at h
  apply A.sheets.coact_injective p
  simpa using h.symm

/-- Torsor sheaf defined by a discontinuous 1-cocycle. -/
def torsor (k : A.D1) (hk : A.δ1 k = 0) :
    Sheets (fun p => A.stalk p) :=
  .ofCoalgebra (fun p t => A.sheets.coact p t + k p)
    { counit := by
        intro p t
        rw [G.extract_add, Sheets.extract_coact, A.extract_of_δ1 k hk, add_zero]
      coassoc := by
        intro p t
        rw [G.dup_add, Sheets.dup_coact, A.dup_of_δ1 k hk, G.map_add_family,
          ← add_assoc]
        congr 1
        exact (map_add (G.mapAddHom A.sheets.coactAddHom) (A.sheets.coact p t) (k p)).symm }

lemma coact_torsor (k : A.D1) (hk : A.δ1 k = 0) (p t) :
    (A.torsor k hk).coact p t = A.sheets.coact p t + k p := by
  rw [torsor, Sheets.coact_ofCoalgebra]

lemma torsor_global_iff (k : A.D1) (hk : A.δ1 k = 0) (t : A.D0) :
    (A.torsor k hk).Global t ↔ A.δ0 t = k := by
  rw [Sheets.global_iff_coact, funext_iff]
  exact forall_congr' fun p => by
    rw [coact_torsor, δ0_apply, sub_eq_iff_eq_add', eq_comm]

lemma torsor_action (k : A.D1) (hk : A.δ1 k = 0) :
    A.sheets.Map₂ (A.torsor k hk) (A.torsor k hk) (fun _ => (· + ·)) := by
  rw [Sheets.map₂_iff_coact]
  intro p a t
  rw [coact_torsor, coact_torsor, Sheets.coact_add]
  exact add_assoc ..

lemma torsor_translate (k : A.D1) (hk : A.δ1 k = 0) {s : A.D0}
    (hs : A.sheets.Global s) :
    (A.torsor k hk).Map (A.torsor k hk) (fun p t => s p + t) :=
  fun {U} _ h => A.torsor_action k hk (hs U) h

lemma torsor_isLocal (k : A.D1) (hk : A.δ1 k = 0)
    (h : A.sheets.IsLocal) : (A.torsor k hk).IsLocal := by
  intro p
  obtain ⟨U, x, t, ht, _⟩ := (A.torsor k hk).exists_good (p := p) 0
  obtain ⟨V, y, f, e, _, _⟩ := h.refine_frame x
  exact ⟨V, y, fun q z => (e q z).trans (.addRight (t q (S.map f q z))), fun i =>
    A.torsor_action k hk (e.good i) ((A.torsor k hk).res f ht)⟩

lemma torsor_lisse (k : A.D1) (hk : A.δ1 k = 0)
    (h : A.sheets.Lisse) : (A.torsor k hk).Lisse :=
  ⟨A.torsor_isLocal k hk h.isLocal, h.finite⟩

variable {A} {B : AbSh S}

/-- An equivariant map from a torsor to an abelian sheaf amounts to
minus a primitive for the image cocycle in that sheaf. -/
lemma torsor_map_iff (k : A.D1) (hk : A.δ1 k = 0) (f : A.Hom B) (s : B.D0) :
    (A.torsor k hk).Map B.sheets (fun p t => f.app p t + s p) ↔
      f.d1 k = - B.δ0 s := by
  rw [Sheets.map_iff_coact, funext_iff]
  refine forall_congr' fun p => ?_
  simp only [coact_torsor, Sheets.coact_add, G.map_add_family,
    f.map.coact, Hom.d1_apply, Pi.neg_apply, δ0_apply]
  have (t : G (fun q => A.stalk q) p) :
      G.map (fun q => f.app q) (t + k p) =
        G.map (fun q => f.app q) t + G.map (fun q => f.app q) (k p) :=
    map_add (G.mapAddHom f.app) t (k p)
  simp only [this, add_assoc, add_right_inj, forall_const, neg_sub, eq_sub_iff_add_eq]
  exact eq_comm

end AbSh

end OAI.NumberTheory.Transcendence
