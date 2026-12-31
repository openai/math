module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Rack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.RollMerge

/-!
# Packing by racks

A rack gives an inner collapse whose total actions are clean.
This yields both versions of mergers: generic, and any models
with readers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac Classical

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live} {d : Model k P}

variable {F : W.Frame d} {I : Set P.I} {z : W.Live}

namespace Panel
variable (r : Panel F I z) (j : Socket I z)

private abbrev trim (I : Set P.I) (s : Finset P.I) := s.filter (· ∈ I)

private theorem within (I : Set P.I) (s) : ↑(trim I s) ⊆ I :=
  fun _ h => (Finset.mem_filter.mp h).2

def localAction (s : Finset P.I) : d.R ≃ₐ[k] d.R :=
  kick (r.bank_sq j (within I s))

private theorem action (s x) :
    r.localAction j s x = r.bank j (trim I s) * x * r.bank j (trim I s) := rfl

private theorem coh {t x} (hx : x ∈ d.onWord t) (ht : j.row ∉ t)
    (s) (h : ∀ i ∈ t, i ∈ I → i ∈ s) :
    r.localAction j s x = r.localAction j t x := by
  let S := trim I s
  let T := trim I t
  let Q := S \ T
  have sub : T ⊆ S := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h i a b,b⟩
  have eq : T ∪ Q = S := Finset.union_sdiff_of_subset sub
  have dis : Disjoint T Q := Finset.disjoint_sdiff
  have q : ↑Q ⊆ I := fun _ a => within I s (Finset.mem_sdiff.mp a).1
  have dis' : Disjoint (insert j.row Q) t := by
    refine Finset.disjoint_insert_left.mpr ⟨ht, Finset.disjoint_left.mpr (fun _ a b => ?_)⟩
    exact (Finset.mem_sdiff.mp a).2 (Finset.mem_filter.mpr ⟨b,q a⟩)
  rw [action,action]
  change r.bank j S * x * r.bank j S = _
  rw [← eq]
  nth_rw 1 [r.bank_union j dis]
  rw [Finset.union_comm T Q, r.bank_union j dis.symm, mul_assoc _ (r.bank j Q),
      (d.commute (r.bank_mem j q) hx dis').eq]
  simp only [mul_assoc]
  rw [← mul_assoc (r.bank j Q), r.bank_sq j q, one_mul]

variable [W.Laws]

theorem action_gain (u v : P.Word) (hu : j.row ∉ u.rows)
    (h : ∀ i ∈ u.rows, j.hit i ∈ v.rows) :
    Gain F (r.localAction j u.rows) u v := by
  have sub : u.rows \ trim I u.rows ⊆ v.rows := by
    intro i hi
    obtain ⟨m,t⟩ := Finset.mem_sdiff.mp hi
    have n : i ∉ I := fun a => t (Finset.mem_filter.mpr ⟨m,a⟩)
    simpa [Socket.hit,n] using h i m
  rcases (trim I u.rows).eq_empty_or_nonempty with e|ne
  · rw [e, Finset.sdiff_empty] at sub
    refine (Gain.extend r.sound sub).adjust ?_
    intro a
    rw [action,e,bank_empty,one_mul,mul_one]
    rfl
  · refine r.bank_gain j (within I u.rows) ne hu (Finset.insert_subset ?_ sub)
    obtain ⟨i,hi⟩ := ne
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    simpa [Socket.hit,b] using h i a

def collapse : Collapse I z d where
  atWord := r.localAction
  coh := r.coh
  supp j {s x} hx hs := by
    obtain ⟨u,rfl⟩ := P.exists_word s
    obtain ⟨v,hv⟩ := P.exists_word (j.image u.rows)
    rw [← hv]
    exact (r.action_gain j u v hs (fun _ hi => hv.symm ▸ j.mem_image hi)).supp r.sound hx
  away j {s x} _ _ off := by
    have e : trim I s = ∅ := Finset.filter_false_of_mem off
    rw [action,e,bank_empty,one_mul,mul_one]
  back j {t x} hx s ht := by
    have sub : insert j.row (trim I s) ⊆ s ∪ t :=
      Finset.insert_subset (Finset.subset_union_right ht)
        (fun _ h => Finset.subset_union_left (Finset.mem_filter.mp h).1)
    have m := d.mono sub (r.bank_mem j (within I s))
    exact (d.onWord _).mul_mem ((d.onWord _).mul_mem m (d.mono Finset.subset_union_right hx)) m
  move p hp j l h s x := by
    have e : trim I (s.map p.emb) = trim I s := by
      ext i
      simp only [trim,Finset.mem_filter, Finset.mem_map]
      refine and_congr_left (fun hi => ⟨?_,fun hs => ⟨i,hs,hp i hi⟩⟩)
      rintro ⟨k,hk,eq⟩
      exact p.injective (eq.trans (hp i hi).symm) ▸ hk
    rw [action,action,map_mul,map_mul, e, r.move_bank j (within I s) p hp l h]

theorem inner : r.collapse.Inner F := by
  intro j s
  obtain ⟨u,a,e,h⟩ := r.bank_clear j (within I s)
  refine ⟨u,a,e.symm ▸ r.bank_sq j (within I s),h,?_⟩
  ext x
  change r.localAction j s x = F.put u a * x * F.put u a
  rw [e,action]

theorem clean (p : P.Move) (hp) : F.Clean (j.hit ∘ p) (r.collapse.total j p hp) := by
  intro u v h
  have gm := Gain.move r.sound u p
  refine (gm.trans (r.action_gain j _ v ?_ ?_)).adjust ?_
  · rw [Pool.Word.rows_move]
    exact Collapse.notMem_map j p _ hp
  · rw [Pool.Word.rows_move]
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    exact h k hk
  · intro a
    rw [Pool.Word.rows_move]
    exact r.collapse.total_eq j p hp (r.sound.mem u a)

end Panel

open Wires.Frame Cardinal

variable [W.Laws] (hs : F.Sound) (ht : F.screen.Stable)
variable (supply : ∀ I : Set P.I, #I ≤ 𝔠 → ∃ z, Nonempty (Rack I z))
variable {M : Type}
include hs ht supply

public theorem merges_reader {m : M → Model k P}
    (R : (a : M) → F.Reader (m a)) (B : Stage m) (amp : ReaderAmplifies R B) :
    B.Merges (fun f => Compatible R f.row f.atModel) := by
  refine merges B (Compatible R) (fun I hi => ?_)
  obtain ⟨z,⟨r⟩⟩ := supply I hi
  let t : Panel F I z := ⟨r,hs,ht⟩
  choose c hc using (fun a => t.inner.lift (R a))
  refine ⟨z,c,fun j p hp => ?_⟩
  suffices h : Compatible R (j.hit ∘ B.rowMove p) (fun a => (c a).total j _ hp) from
    ⟨h,amp h⟩
  exact ⟨_, t.clean j (B.rowMove p) hp, fun a => hc a j (B.rowMove p) hp⟩

public theorem merges_generic (B : Stage (fun _ : M => d)) (amp : F.Amplifies B) :
    B.Merges F.CleanFold := by
  let ok : Policy (fun _ : M => d) := fun row g => ∃ h : d.R →ₐ[k] d.R,
    (∀ a, g a = h) ∧ F.Clean row h
  have good (f : B.Fold) (h : ok f.row f.atModel) : F.CleanFold f :=
    let ⟨_,e,i⟩ := h
    ⟨fun a b => (e a).trans (e b).symm, fun a => (e a).symm ▸ i⟩
  suffices b : B.Merges (fun f => ok f.row f.atModel) by
    constructor
    · intro I J i j h
      obtain ⟨_,_,u,w⟩ := b.pack I J i j h
      exact ⟨_,_,good _ u,w⟩
    · intro A I J i j h
      obtain ⟨_,_,u,w⟩ := b.return_ A I J i j h
      exact ⟨_,_,good _ u,w⟩
  refine merges B ok (fun I hi => ?_)
  obtain ⟨z,⟨r⟩⟩ := supply I hi
  let t : Panel F I z := ⟨r,hs,ht⟩
  refine ⟨z, fun _ => t.collapse, fun j p hp => ?_⟩
  let l := B.rowMove p
  have c := t.clean j l hp
  refine ⟨⟨_,fun _ => rfl,c⟩,?_⟩
  intro s x hx
  obtain ⟨u,rfl⟩ := P.exists_word s
  obtain ⟨v,hv⟩ := P.exists_word (u.rows.image (j.hit ∘ l))
  obtain ⟨Y,e,p,q,g⟩ := c u v (fun _ hi => hv.symm ▸ Finset.mem_image_of_mem _ hi)
  choose f hf using (fun a => hs.exists_put u (B.valid hx a))
  obtain rfl : x = fun a => F.put u (f a) := (funext hf).symm
  rw [← hv]
  convert amp _ _ _ _ p q f hx using 1
  exact funext fun _ => g _
