module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecSpec
public import OAI.NumberTheory.Transcendence.Eff.External
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Availability and determinism for external codes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

open Matrix MumfordTate Groups

variable {α β : Type*}

lemma admits_nat (n : ℕ) : (Format.nat n).Admits := ⟨_, rfl⟩

lemma admits_pair {p q : Format} (h : p.Admits) (k : q.Admits) : (p ∧ₙ q).Admits := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  use Nat.pair x y
  simp [Format.pair, h, k]

lemma admits_provide {f : α → Format} (x : α) (h : (f x).Admits) :
    (provide f).Admits := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,x,h⟩

lemma admits_table {f : α → Format} {l : Label α}
    (h : ∀ i, (f i).Admits) : (table l f).Admits := by
  choose v hv using h
  exact ⟨_,v,hv,rfl⟩

lemma admits_rat (x : ℚ) : (Format.rat x).Admits :=
  ⟨_, encodeRat x, decodeRat_encodeRat x, rfl⟩

lemma spanning_admits (i : Idx) (l : List (i → ℚ)) :
    (Format.spanning .rat (i := i)
      (Submodule.span ℂ ((fun v => (algebraMap ℚ ℂ) ∘ v) '' {v | v ∈ l}))).Admits := by
  have h : (Format.list (.vec i.label .rat) l).Admits :=
    admits_table (fun _ => admits_table (fun _ => admits_rat _))
  obtain ⟨n,h⟩ := h
  exact ⟨n,l,rfl,h⟩

lemma Problem.admits (geo : Geometry) (x : Problem) : x.input.Admits := by
  rcases x with ⟨K,i,e⟩
  change (.field K ∧ₙ e.input).Admits
  apply admits_pair (geo.field K).1
  induction e <;> rw [Expr.input] <;>
    apply admits_pair (admits_nat _) <;> apply admits_pair (admits_nat _)
  case rat => exact admits_pair (geo.rat.object _) (geo.rat.bases ..)
  case cell => exact admits_pair ((geo.field K).2.object _) ((geo.field K).2.bases ..)
  case tate | unit => exact admits_nat _
  case sum | tens => exact admits_pair (by assumption) (by assumption)
  case dual => assumption
  case sub | quot =>
    exact admits_pair (by assumption)
      (admits_table (fun _ => admits_table (fun _ => admits_rat _)))

lemma unambiguous_alg : Unambiguous Format.alg := by
  rintro x y n ⟨z,hx,(rfl : n = _)⟩ ⟨w,hy,h⟩
  have := Encodable.encode_injective h
  subst w
  exact hx.symm.trans hy

lemma table_eq {l : Label α} {f g : α → Format} {n : ℕ}
    (hf : (table l f).accepts n) (hg : (table l g).accepts n) (i : α) :
    ∃ m, (f i).accepts m ∧ (g i).accepts m := by
  obtain ⟨v,hv,rfl⟩ := hf
  obtain ⟨w,hw,h⟩ := hg
  replace h := List.ofFn_injective (Encodable.encode_injective h)
  replace h : v i = w i := by simpa using congrFun h (l.equiv i)
  exact ⟨v i, hv i, h.symm ▸ hw i⟩

lemma Unambiguous.vec {cf : β → Format} (h : Unambiguous cf)
    (l : Label α) : Unambiguous (Format.vec l cf) := by
  intro v w n hv hw
  funext i
  obtain ⟨m,hm,hm'⟩ := table_eq hv hw i
  exact h _ _ _ hm hm'

namespace Expr

variable {K : IntermediateField ℚ ℂ} {i j : Idx}

lemma dR_eq (X X' : Sys K i) (Y Y' : Sys K j) (b : Matrix j i ℚ) (n : ℕ)
    (h : (dRMat X Y b).accepts n) (k : (dRMat X' Y' b).accepts n) :
    X.dR Y (b.map (algebraMap ℚ ℂ)) = X'.dR Y' (b.map (algebraMap ℚ ℂ)) := by
  obtain ⟨d,e,h⟩ := h
  obtain ⟨d',e',k⟩ := k
  rw [← e, ← e']
  have u : Unambiguous (@Format.coeff K) := fun _ _ _ a b =>
    Subtype.ext (unambiguous_alg _ _ _ a b)
  rw [(u.vec _).vec _ d d' n h k]

lemma frames_unique (pp : Deep.PP) (e : Expr K i) : Unambiguous (e.frames pp) := by
  induction e <;> intro X X' n h h' <;> rw [frames] at h h'
  case rat | cell | unit | tate => exact h.1.trans h'.1.symm
  case sum ih jh | tens ih jh =>
    obtain ⟨Y,Z,⟨_,_,rfl⟩,a,b⟩ := h
    obtain ⟨Y',Z',⟨_,_,rfl⟩,a',b'⟩ := h'
    rw [ih _ _ _ a a', jh _ _ _ b b']
  case dual ih =>
    obtain ⟨Y,⟨_,rfl⟩,a⟩ := h
    obtain ⟨Y',⟨_,rfl⟩,a'⟩ := h'
    rw [ih _ _ _ a a']
  case sub ih =>
    obtain ⟨Y,⟨_,m,inj⟩,a,d⟩ := h
    obtain ⟨Y',⟨_,m',_⟩,a',d'⟩ := h'
    obtain rfl := ih _ _ _ a a'
    refine RSys.ext (inv_injective (Units.ext (mat_cancel_left inj ?_)))
      (funext fun s => Units.ext (mat_cancel_left inj ((m.comm s).trans (m'.comm s).symm)))
    rw [X.dR_comm_inv Y, X'.dR_comm_inv Y, dR_eq _ _ _ _ _ _ d d']
  case quot ih =>
    obtain ⟨Y,⟨_,m,sur⟩,a,d⟩ := h
    obtain ⟨Y',⟨_,m',_⟩,a',d'⟩ := h'
    obtain rfl := ih _ _ _ a a'
    refine RSys.ext (Units.ext (mat_cancel_right sur ?_))
      (funext fun s => Units.ext (mat_cancel_right sur ((m.comm s).symm.trans (m'.comm s))))
    rw [← Y.dR_comm X, ← Y.dR_comm X', dR_eq _ _ _ _ _ _ d d']

end Expr
end OAI.NumberTheory.Transcendence.Effective.Codec
