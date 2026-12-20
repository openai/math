module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tin
public import OAI.NumberTheory.RankCircuits.Flow.Pack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square


namespace Tin
open Flow Real

variable {F : Flow} {A B I : Type} [AddCommGroup A] [AddCommGroup B]

def Small (f : A →+ (I → ℤ)) (w : ℝ) (d : Deck F A) :=
  ∀ a ∈ d.support, ∀ i, |(f a i : ℝ)| ≤ w

variable {f : A →+ (I → ℤ)} {w z : ℝ} {d e : Deck F A}

namespace Small

theorem mono (h : Small f w d) (l : w ≤ z) : Small f z d :=
  fun _ m i => (h _ m i).trans l

theorem map {g : B →+ (I → ℤ)} {p : A →+ B} (h : Small (g.comp p) w d) :
    Small g w (d.map p) := by
  intro a m; rw [Deck.support_map] at m
  obtain ⟨b,m,rfl⟩ := m
  exact h b m

theorem of_map {g : B →+ (I → ℤ)} {p : A →+ B} (h : Small g w (d.map p)) :
    Small (g.comp p) w d :=
  fun _ m => h _ (by rw [Deck.support_map]; exact ⟨_,m,rfl⟩)

theorem zero (f : A →+ (I → ℤ)) : Small f 0 (0 : Deck F A) := by
  simp [Small]

theorem add (h : Small f w d) (k : Small f z e) : Small f (w+z) (d+e) := by
  intro a m i; rw [Deck.support_add] at m
  obtain ⟨x,m,y,n,rfl⟩ := m
  rw [_root_.map_add, Pi.add_apply, Int.cast_add]
  exact (abs_add_le ..).trans (add_le_add (h _ m i) (k _ n i))


theorem both (h : Small f (exp w) d) (k : Small f (exp z) e) :
    Small f (exp (max w z + 1)) (d+e) := by
  apply (h.add k).mono
  rw [exp_add]
  nlinarith [exp_le_exp.mpr (le_max_left w z), exp_le_exp.mpr (le_max_right w z),
    exp_pos (max w z), add_one_le_exp 1]

theorem nsmul (h : Small f w d) (n : ℕ) : Small f (n*w) (n • d) := by
  induction n with
  | zero => simpa using zero f
  | succ _ ih => simpa [add_mul,add_smul] using ih.add h

theorem expand (h : Small f (exp w) d) {n : ℕ} {x : ℝ} (nx : n ≤ exp x) :
    Small f (exp (w+x)) (n • d) := by
  rw [add_comm,exp_add]
  exact (h.nsmul _).mono (by gcongr)

theorem ent_le [Flow.Laws F] [Finite I] (h : Small f (exp w) d) (hw : 0 ≤ w)
    (inj : Function.Injective f) :
    d.ent ≤ Nat.card I * (w+2) := by
  have := d.support_nonempty.coe_sort
  have := d.support_finite.to_subtype
  exact d.ent_le_log.trans (log_card_le hw (inj.comp Subtype.val_injective) (fun a => h _ a.2))

end Small


section

variable (e : A ≃+ (I → ℤ)) (w : ℝ)

def embed (b : I → X w) := e.symm (fun i => put (b i))

theorem injective : Function.Injective (embed e w) :=
  fun _ _ h => funext fun _ => inj_put w (congrFun (e.symm.injective h) _)

def Box (a : A) := ∀ i, In w (e a i)

theorem box_embed (b : I → X w) : Box e w (embed e w b) := by
  intro i; simpa [embed] using in_put (b i)

theorem box_iff (a : A) : Box e w a ↔ ∃ b, embed e w b = a := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; apply box_embed⟩
  choose b g using fun i => (h i).surj
  exact ⟨b,e.symm_apply_eq.mpr (funext g)⟩

variable (F) [Finite I] [Good F]

def cube : Packet F A :=
  let p := (Good.fresh (F := F) (I → X w)).choose
  ⟨p.desk, embed e w ∘ p.signal, (injective ..).comp p.inj⟩

theorem budget_cube : (cube F e w).deck.Budget 0 :=
  (Packet.budget _).mono (Good.fresh (F := F) (I → X w)).choose_spec.2.1.le

theorem ent_cube : (cube F e w).deck.ent = Nat.card I * log (side w) := by
  rw [Packet.ent_deck]
  refine (Good.fresh (F := F) (I → X w)).choose_spec.2.2.trans ?_
  simp [X,Nat.card_fun,log_pow]

theorem ent_cube_lo : Nat.card I * w ≤ (cube F e w).deck.ent := by
  rw [ent_cube]; gcongr; exact log_side_lo w


theorem support_cube {a} : a ∈ (cube F e w).deck.support ↔ Box e w a := by
  rw [Packet.support_deck,box_iff]
  have h := (Good.fresh (F := F) (I → X w)).choose_spec.1
  constructor
  · rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨b,rfl⟩; obtain ⟨_,rfl⟩ := h b; exact ⟨_,rfl⟩

theorem small_cube : Small e.toAddMonoidHom (exp w) (cube F e w).deck :=
  fun _ m i => ((support_cube ..).mp m i).abs.le

end

end Tin
end OAI.NumberTheory.RankCircuits.Square
