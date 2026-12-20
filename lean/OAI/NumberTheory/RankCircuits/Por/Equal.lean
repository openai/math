/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Layers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Arena HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}

section
variable {s : Obs G} {R S U V : X.Sub}

lemma eye_image (f : X ⟶ₕ Y) (h : U ⊆[s] V) : f.image U ⊆[s] f.image V :=
  f.image_leAt.mpr (h.trans (f.image_leAt.mp (.refl _)))

lemma ee_image (f : X ⟶ₕ Y) (h : U ≡[s] V) : f.image U ≡[s] f.image V :=
  ⟨eye_image f h.1, eye_image f h.2⟩

lemma eye_into (h : R ⊆[s] U) (k : R ⊆[s] V) : R ⊆[s] U ⊓ V :=
  fun _ x => Sub.mem_inf.mpr ⟨h x, k x⟩

lemma eye_from (h : U ⊆[s] R) (k : V ⊆[s] R) : U ⊔ V ⊆[s] R := by
  intro x m
  obtain ⟨y,a,z,b,rfl⟩ := Sub.mem_sup.mp m
  exact R.add_mem (h a) (k b)

lemma eye_inf (h : R ⊆[s] U) (k : S ⊆[s] V) : R ⊓ S ⊆[s] U ⊓ V :=
  eye_into ((LeAt.of_le inf_le_left).trans h) ((LeAt.of_le inf_le_right).trans k)

lemma eye_sup (h : R ⊆[s] U) (k : S ⊆[s] V) : R ⊔ S ⊆[s] U ⊔ V :=
  eye_from (h.trans (.of_le le_sup_left)) (k.trans (.of_le le_sup_right))

lemma ee_inf (h : R ≡[s] U) (k : S ≡[s] V) : R ⊓ S ≡[s] U ⊓ V :=
  ⟨eye_inf h.1 k.1,eye_inf h.2 k.2⟩

lemma ee_sup (h : R ≡[s] U) (k : S ≡[s] V) : R ⊔ S ≡[s] U ⊔ V :=
  ⟨eye_sup h.1 k.1,eye_sup h.2 k.2⟩

namespace Board
variable (P : Board G)

lemma dim_le (h : U ⊆ₐ[P.g] V) : U.dim ≤ₐ[P.prec] V.dim := by
  rtrop [P.gap,h.approx_dim]

lemma dim_eq (h : U ≡ₐ[P.g] V) : U.dim =ₐ[P.prec] V.dim :=
  (P.dim_le h.1).antisymm (P.dim_le h.2)

lemma equal (h : U ⊆ₐ[P.g] V) (d : V.dim ≤ₐ[P.prec] U.dim) : U ≡ₐ[P.g] V :=
  h.eq_of_approx_dim (by rtrop [P.gap])

lemma leak_le (h : R ⊆ₐ[P.g] U) (k : V ⊆ₐ[P.g] S) :
    R.leak S ≤ₐ[P.prec] U.leak V := by
  have a : R.leak U ≺ₐ[P.prec] 1 := by rtrop [P.gap,h.tiny]
  have b : V.leak S ≺ₐ[P.prec] 1 := by rtrop [P.gap,k.tiny]
  trop [R.leak_triangle U S,U.leak_triangle V S]

lemma leak_eq (h : R ≡ₐ[P.g] U) (k : S ≡ₐ[P.g] V) :
    R.leak S =ₐ[P.prec] U.leak V :=
  (P.leak_le h.1 k.2).antisymm (P.leak_le h.2 k.1)

end Board
end

def Match (g : Scale) (A B : X.Flag) :=
  ∀ t, A.cut t ≡ₐ[g] B.cut t

namespace Match
variable {g : Scale} {A B K : X.Flag}

@[refl] lemma refl (A : X.Flag) : Match g A A := fun _ => .refl _

@[symm] lemma symm (h : Match g A B) : Match g B A := fun t => (h t).symm

lemma trans (h : Match g A B) (k : Match g B K) : Match g A K :=
  fun t => (h t).trans (k t)

lemma push (h : Match g A B) {u : X ⟶ₕ Y} (e : u.Surjective) :
    Match g (e.push A) (e.push B) := fun t => ee_image u (h t)
end Match

lemma Board.near (P : Board G) (s : P.Sized X) {A B : X.Flag}
    (h : Match P.g A B) (a : A.Fits P.g) (b : B.Fits P.g) :
    A.nd B ≺ₐ[P.prec] 1 := by
  have k : A.chordSq B ≤ₐ[P.prec] 1 * B.chordSq B :=
    a.chordSq_ale b zero_le_one
      (fun t u _ => by rw [one_mul]; exact P.leak_le (h t).1 (.refl _))
      (fun t u _ => by rw [one_mul]; exact P.leak_le (.refl _) (h u).2)
      (by rtrop [P.gap])
  rw [B.chordSq_self,mul_zero] at k
  change A.pondSq B + B.pondSq A ≤ₐ[P.prec] 0 at k
  rw [← chord_eq] at k
  trop [A.nd_sq B,P.volume s]

lemma push_fits {g : Scale} {A : X.Flag} {u : X ⟶ₕ Y}
    (e : u.Surjective) (a : A.Fits g) : (e.push A).Fits g :=
  a.map e.cutMap
