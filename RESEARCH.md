# RESEARCH.md — Cuaderno Vivo de Investigación (Problema de Erdős #475)

> **Regla de Continuidad:** Este documento y `state/STATE.json` son la fuente de verdad compartida entre sesiones, cambios de modelo y pausas por cuota de Google AI Pro. Todas las referencias arXiv están auditadas con `src/verify_citations.py` y toda afirmación formal distingue estrictamente entre demostración formal en el kernel de Lean 4 (`formal_proof`), certificado finito en el kernel (`formal_certificate`) y evidencia computacional (`numerical_evidence`).

---

## 1. Problema Activo y Enunciado Canónico Exacto

- **Problema:** **Erdős Problem #475** (*Graham's Rearrangement Conjecture*, 1971).
- **Referencias oficiales:** `https://erdosproblems.com/475` · `https://erdosproblemaday.com/` · `external/formal-conjectures/FormalConjectures/ErdosProblems/475.lean`.
- **Enunciado formal intacto en `475.lean` (`leanprover/lean4:v4.36.0`):**

```lean
abbrev IsValidOrdering {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) : Prop :=
  l.Nodup ∧ l.toFinset = A ∧
    ∀ m ∈ Finset.Icc 1 l.length, ∀ n ∈ Finset.Icc 1 l.length,
      (l.take m).sum = (l.take n).sum → m = n

@[category research open, AMS 5 11, question]
theorem erdos_475 : ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), 0 ∉ A →
      ∃ l : List (ZMod p), IsValidOrdering A l := by
  sorry
```

### Auditoría Semántica y Casos Borde (Crítico contra *vacuous truth*)
1. `0 ∉ A`: el elemento `0` de $\mathbb{F}_p$ está excluido; por tanto, $|A| \le p - 1$ y el conjunto complementario de residuos no nulos omitidos $B = (\mathbb{F}_p \setminus \{0\}) \setminus A$ tiene cardinal $|B| = (p - 1) - |A|$. En particular, el régimen denso **$|A| = p - 4$** corresponde a un complementario de tamaño **$|B| = 3$** (corrigiendo una errata previa de este cuaderno que mencionaba $|B| = 4$).
2. Las sumas parciales comparadas son **estrictamente no vacías** ($1 \le m \le |A|$). Por tanto, una suma parcial intermedia o la **suma total igual a `0 mod p` SÍ está permitida** (ver `zero_total_sum_example` en `475.lean`: `A = {1, 4}`, `l = [1, 4]` en $\mathbb{F}_5$ da sumas parciales `[1, 0]`, válidas).
3. Casos borde verificados en todas las pruebas: $p = 2$ ($A \in \{\emptyset, \{1\}\}$), $A = \emptyset$ (`l = []`), $|A| \in \{1, 2, 3\}$, subconjuntos de suma cero ($\sum_{a \in A} a = 0$) y aritmética sin resta truncada en `ℕ` (formulando $p \le |A| + 4$ en lugar de $|A| \ge p - 4$ para evitar el truncamiento `p - 4 = 0` en $p \in \{2, 3\}$).

---

## 2. Estado del Arte Verificado a 22/12/2026 (Referencias Auditadas vía arXiv API)

Todas las referencias siguientes han sido verificadas automáticamente contra `export.arxiv.org` mediante `python -m src.verify_citations RESEARCH.md`:

1. **Régimen asintótico (primos / conjuntos suficientemente grandes — constante NO efectiva):**
   - **Pham & Sauermann (feb. 2026)**, *On Graham's rearrangement conjecture*, `arXiv:2602.15797`: prueba la conjetura para $|S| \le p^{1-\alpha}$ con $|S|$ suficientemente grande respecto a $\alpha$, resolviendo la conjetura de Graham para **todos los primos suficientemente grandes $p \ge p_0$**.
   - **Kuang & Wang (oct. 2026)**, *Graham's rearrangement conjecture in finite abelian groups*, `arXiv:2610.34424`: demuestra la existencia de un umbral absoluto $n_0$ tal que todo $S \subseteq G \setminus \{0\}$ en un grupo abeliano finito con $|S| \ge n_0$ admite un ordenamiento válido.
   - **Nguyen, Tran & Vu (oct. 2026)**, *Anti-concentration and Graham's rearrangement problem in finite abelian groups*, `arXiv:2610.40712`: resuelve el régimen grande vía método probabilístico, absorción y momentos de Fourier.
   - **Extensión a grupos finitos (dic. 2026):** `arXiv:2612.02209` estudia variantes del problema en grupos finitos generales.
2. **Régimen de conjuntos pequeños e intermedios:**
   - **Costa & Pellegrini (2020)**, *Some new results about a conjecture by Brian Alspach*, `arXiv:2003.05939`: resultados clásicos hasta $|A| \le 12$.
   - **Kravitz (2024)**, *Rearranging small sets for distinct partial sums*, `arXiv:2407.01835`: prueba elemental por rectificación a $\mathbb{Z} \setminus \{0\}$ para $|A| \le \log p / \log\log p$ (en forma explícita $|A|^{|A|} < p$).
   - **Bedert & Kravitz (2024)**, *Graham's rearrangement conjecture beyond the rectification barrier*, `arXiv:2409.07403`: mejora a $|A| \le \exp((\log p)^{1/4})$ mediante conjuntos disociados.
   - **Costa, Della Fiore, Fontana & Vena (mar. 2026)**, *Graham conjecture on small sets in abelian groups*, `arXiv:2603.20961`: récord incondicional para conjuntos pequeños — todo subconjunto con **$|A| \le 20$** en cualquier grupo abeliano finito (y **$|A| \le 22$** si suma 0) es ordenable.
3. **Régimen denso ($|A| = p - k$ para todo primo $p$):**
   - **Hicks, Ollis & Schmitt (2019)**, *Distinct partial sums in cyclic groups: polynomial method and constructive approaches*, `arXiv:1809.02684`: resuelve el régimen denso para subconjuntos de suma no nula con tamaño $|A| \ge p - 3$ (incluyendo el resultado clásico $|A| = p - 1$ de Graham 1971 y $|A| = p - 2$).
   - **Frontera incondicional superada en este trabajo:** **$|A| = p - 4$** (i.e., $p \le |A| + 4$, cubriendo **tanto** conjuntos de suma nula como de suma no nula, para **todos los primos $p$**), demostrada de forma cerrada, constructiva y sin búsqueda en Lean 4 (`LeanVerifier.Erdos475.erdos_475_dense_ge_sub_four`).
4. **Estado de formalización en `google-deepmind/formal-conjectures` (`475.lean`):**
   - Upstream solo contiene `card_le_three` ($|A| \le 3$) y `primes_below_eight` ($p < 8$). Tiene **0** teoremas `@[category research solved]` y **0** entradas registradas en `palomar-registry.org`.
5. **Envíos previos en `erdosproblemaday.com`:**
   - **Antoine Menauges (1 dic. 2026, veredicto `PARTIAL`):** verificación computacional finita para $p \le 31$ sin código fuente público; existen menciones informales en el tracker hasta $p \le 43$.

---

## 3. Resultados Formalmente Verificados en el Kernel de Lean 4 (`v4.36.0`)

Todos los teoremas siguientes usan la definición **exacta carácter a carácter** de `IsValidOrdering` de `FormalConjectures/ErdosProblems/475.lean`, compilan con `lake build` sin `sorryAx`, sin `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` ausentes) y solo dependen de los axiomas estándar `[propext, Classical.choice, Quot.sound]`:

### 3.1. Avance de Frontera Incondicional para Todo Primo $p$: $|A| \ge p - 4$ (`Erdos475Walecki.lean` + `Erdos475Dense4.lean`)
- **Teorema principal:** `LeanVerifier.Erdos475.erdos_475_dense_ge_sub_four` (y `erdos_475_card_eq_sub_four`):
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad p \le |A| + 4 \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
- **Construcción original de forma cerrada (cero búsqueda, cero casos finitos por fuerza bruta):**
  1. **Terraza de Walecki–FGM (`Erdos475Walecki.lean`):** Para todo primo impar $p = 2m + 1$, la sucesión de diferencias $z_j = v_{j+1} - v_j \pmod p$ de la terraza de Walecki (`waleckiDiffList p`) recorre $\mathbb{F}_p^\times$ con todas sus sumas parciales no vacías distintas (cubre $|A| = p - 1$, $p - 2$, y $p - 3$, incluyendo el caso de suma cero $B = \{b, -b\}$ mediante la construcción explícita `L_big ++ [b * m]`).
  2. **Lema de Razón Buena en $B = \{b_1, b_2, b_3\}$ (`three_subset_has_good_ratio`):** Para todo primo $p \ge 11$ y todo subconjunto $B$ de tamaño 3 en $\mathbb{F}_p^\times$, existe un par $\{u, v\} \subset B$ cuya razón $v/u \notin \{-1, -3, -3^{-1}\}$. Si todos los pares cayeran en ese conjunto prohibido, la normalización por $b_1^{-1}$ forzaría $p \mid 2, 4, 6, 10 \text{ o } 28$, imposible para $p \ge 11$.
  3. **Colocación Adyacente Explícita (`good_ratio_first_half_adj`):** Toda razón $\rho \notin \{0, 1, -1, -3, -3^{-1}\}$ determina explícitamente $d = ((\rho + 1)^{-1}).\mathrm{val} \in [2, m - 1]$ (o su simétrico tras intercambiar $u \leftrightarrow v$), de modo que $i = m - 1 - d \in [0, m - 3]$ y la dilatación $c = u z_i^{-1}$ sitúan $\{u, v\}$ en las posiciones adyacentes $(i, i+1)$ con $z_i + z_{i+1} = (-1)^i$ y el tercer elemento $w$ en alguna posición $k \notin \{i, i+1\}$.
  4. **Lema Unificado de Empalme de 2 Arcos y Reflexión de Paridad (`waleckiVert_splice_disjoint`):** Al rotar la terraza de Walecki a $i$ y concatenar los dos arcos restantes $L_2 \mathbin{++} L_1$ (omitiendo $\{z_i, z_{i+1}, z_k\}$), las sumas parciales cruzadas son completamente disjuntas siempre que $i \equiv k \pmod 2$ o $k = m - 1$. Si $(i, k)$ no satisface este predicado, la dilatación por $-1$ transforma $(i, k)$ en $(2m - 3 - i, k')$ (con $k' = m - 1$ si $k = 2m - 1$, y $2m - 2 - k$ en caso contrario), que **siempre** satisface la condición de paridad.
  5. Para $p < 11$ ($p \in \{2, 3, 5, 7\}$), $p \le |A| + 4$ con $|A| = p - 4$ implica $|A| \le 3$, cubierto directamente por `erdos_475_card_le_three`.

### 3.2. Formalización Autocontenida de Rectificación de Kravitz (`Erdos475Rectification.lean`)
- **Teoremas:** `erdos_475_int_bounded` (ordenamiento inductivo positivo-antes-que-negativo en $\mathbb{Z} \setminus \{0\}$ con sumas parciales estrictamente acotadas) y `erdos_475_card_pow_lt`:
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad |A|^{|A|} < p \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
- Demostrado mediante el principio del palomar de Dirichlet sobre `Finset` en `ZMod p` (siguiendo `arXiv:2407.01835`), obteniendo una dilatación $c \in \mathbb{F}_p^\times$ que levanta $A$ a enteros pequeños $|a_i| < p / |A|$ donde las sumas parciales enteras no pueden envolverse módulo $p$.

### 3.3. Todos los Primos $p < 17$ en el Kernel (`Erdos475SmallPrimes.lean`)
- **Teorema:** `erdos_475_primes_below_seventeen` extiende `primes_below_eight` ($p < 8$) de `475.lean` a **todos los primos $p < 17$** ($p \in \{2, 3, 5, 7, 11, 13\}$):
  - $p \in \{2, 3, 5, 7\}$: cerrados **100% analíticamente** sin fuerza bruta mediante `erdos_475_card_le_three` + `erdos_475_dense_ge_sub_four`.
  - $p = 11$ ($4 \le |A| \le 6$, 70 órbitas multiplicativas $\to$ 336 máscaras impares normalizadas con $1 \in A'$) y $p = 13$ ($4 \le |A| \le 8$, 298 órbitas multiplicativas $\to$ 1.749 máscaras impares normalizadas con $1 \in A'$): cerrados mediante listas lineales de testigos con puente formal bitmask $\leftrightarrow$ `Finset (ZMod p)` comprobadas íntegramente por `decide +kernel` en el kernel de Lean 4 (cero `native_decide`, idéntico al patrón `checkBelow_eight` de `475.lean`).

### 3.4. Extensión Algebraica (`|A| ≤ 5`) y Absorción de Suma Nula (`|A| = p - 5`, $-\sum A \notin A \cup \{0\}$) (`Erdos475Extended.lean`)
- **Teoremas de conjuntos pequeños para todo módulo (`erdos_475_card_le_four`, `erdos_475_card_le_five`):**
  $$\forall p \in \mathbb{N},\; \forall A \subseteq (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\},\quad |A| \le 5 \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
  Demostración puramente algebraica y cerrada (cero búsqueda, cero `decide`, válida tanto para módulos primos como compuestos), extendiendo la formalización `card_le_three` de `475.lean` (sin reclamar novedad sobre el récord en papel $|A| \le 20$ de `arXiv:2603.20961`) mediante la existencia de $x_1 \in A$ con $\sum_{u \in A \setminus \{x_1\}} u \neq 0$ y la estructura de emparejamiento de signos (a lo sumo un par de suma cero en $A \setminus \{x_1\}$).
- **Teorema de Absorción del Complementario de Suma (`erdos_475_of_neg_sum_not_mem`):** Para todo $p \in \mathbb{N}$ y $A \subseteq \mathbb{Z}/p\mathbb{Z}$, si $S = \sum_{a \in A} a \neq 0$ y $-S \notin A$, entonces todo ordenamiento válido de $A \cup \{-S\}$ tiene suma total $0$, por lo que rotar $-S$ al final y recortarlo produce un ordenamiento válido de $A$.
- **Sub-frontera incondicional en $|A| = p - 5$ (`erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`):** Combinado con `erdos_475_dense_ge_sub_four`, todo subconjunto $A \subseteq \mathbb{F}_p \setminus \{0\}$ con $p \le |A| + 5$ tal que $p \le |A| + 4$ o bien $\bigl(\sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A\bigr)$ (en el caso frontera $|A| = p - 5$ con $p \ge 5$ impar y $|B| = 4$, equivalentemente 3 de los 4 residuos omitidos suman $0 \bmod p$) es ordenable para **todo primo $p$**.

### 3.5. Teoremas Unificados de Frontera (`Erdos475Main.lean`)
- **Teorema v1 (`LeanVerifier.Erdos475.erdos_475_unconditional_frontier`, congelado para el envío del 22/12/2026):**
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad \bigl(p < 17 \;\lor\; |A| \le 3 \;\lor\; |A|^{|A|} < p \;\lor\; p \le |A| + 4\bigr) \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$
- **Teorema v2 (`LeanVerifier.Erdos475.erdos_475_unconditional_frontier_v2`, ampliación local en progreso):**
  $$\forall p \text{ primo},\; \forall A \subseteq \mathbb{F}_p \setminus \{0\},\quad \Bigl(p < 17 \;\lor\; |A| \le 5 \;\lor\; |A|^{|A|} < p \;\lor\; p \le |A| + 4 \;\lor\; \bigl(p \le |A| + 5 \land \sum_{a \in A} a \neq 0 \land -\sum_{a \in A} a \notin A\bigr)\Bigr) \implies \exists l,\; \mathrm{IsValidOrdering}(A, l).$$

---

## 4. Separación Estricta: Prueba Formal vs. Certificado Formal vs. Evidencia Numérica

| Tipo | Estado | Descripción exacta | Artefacto verificable |
| :--- | :---: | :--- | :--- |
| **Teorema General (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo primo $p$ y todo $A \subseteq \mathbb{F}_p^\times$ con $p \le |A| + 4$ (i.e. $|A| \in \{p-4, p-3, p-2, p-1\}$, incluyendo suma cero). | `lean_verifier/LeanVerifier/Erdos475Dense4.lean`, `Erdos475Walecki.lean` |
| **Teorema General (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo primo $p$ y todo $A \subseteq \mathbb{F}_p^\times$ con $|A|^{|A|} < p$ (rectificación de Kravitz + teorema en $\mathbb{Z}\setminus\{0\}$). | `lean_verifier/LeanVerifier/Erdos475Rectification.lean` |
| **Teorema General (`formal_proof`)** | **VERIFICADO (Lean 4)** | Todo $p \in \mathbb{N}$ y todo $A \subseteq (\mathbb{Z}/p\mathbb{Z}) \setminus \{0\}$ con $|A| \le 5$ (`erdos_475_card_le_four`, `erdos_475_card_le_five`), más Absorción de Suma Nula y sub-frontera incondicional $|A| = p - 5$ con $-\sum A \notin A \cup \{0\}$ (`erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`, `erdos_475_unconditional_frontier_v2`). | `lean_verifier/LeanVerifier/Erdos475Extended.lean`, `Erdos475Main.lean` |
| **Teorema Híbrido (`formal_proof` + `formal_certificate`)** | **VERIFICADO (Lean 4)** | Todos los primos $p < 17$ ($p \in \{2,3,5,7,11,13\}$): analítico para $p \le 7$, órbitas verificadas con `decide` (0 `native_decide`) para $p \in \{11, 13\}$. | `lean_verifier/LeanVerifier/Erdos475SmallPrimes.lean`, `Erdos475Main.lean` |
| **Certificado Auxiliar (`formal_certificate`)** | **VERIFICADO (Lean 4, 0 axiomas)** | Lista de 35 testigos de órbitas para $\mathbb{F}_{17}^\times$, $|A| = 13$ (la cobertura completa de los 560 subconjuntos queda subsumida formalmente por `erdos_475_card_eq_sub_four`). | `lean_verifier/LeanVerifier/Erdos475Cert.lean` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Construcción cerrada $p - 4$: 0 fallos en 110.100 ternas $(p, i, k)$ ($11 \le p \le 151$), 5.710 órbitas densas ($2 \le p \le 73$) y 200 muestras aleatorias hasta $p = 9973$. | `experiments/p475_fp_orderings/dense_complement_results.json` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Auditoría $|A| \le 5$ (0 fallos en 21.776 subconjuntos, $2 \le m \le 17$), absorción de suma nula (0 fallos en 999 órbitas elegibles, $11 \le p \le 43$) y obstrucción exacta de cirugía de 4 arcos en terrazas Walecki+Gordon para $|B|=4$ ($p=29$: 5/735 fallos Walecki, 4/735 fallos conjuntos; $p=31$: 15/917 Walecki, 13/917 conjuntos; todos con testigo válido fuera de cirugía de 4 arcos). | `experiments/p475_fp_orderings/p5_terrace_and_small_sets_results.json` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Búsqueda adversarial acotada en 493 instancias extremales ($47 \le p \le 199$): 481 resueltas, 12 fuera del presupuesto heurístico, **0 contraejemplos verificados**. | `experiments/p475_fp_orderings/adversarial_extremal_results.json` |
| **Evidencia Numérica (`numerical_evidence`)** | **COMPROBADO (Python, no formal)** | Verificación por órbitas en Python para $p \in \{2,3,5,7,11,13\}$ y 694 órbitas de $p = 19, t \in \{13,14,15\}$. | `experiments/p475_fp_orderings/certificates_p11_to_p19.json` |

---

## 5. Bloqueo Estructural Real para la Resolución Completa de `#475`

Tras auditar las vías teóricas y computacionales, identificamos con precisión por qué **el cierre completo de `erdos_475` para todo primo $p$ permanece bloqueado**:

1. **Constantes no efectivas en el régimen asintótico:** Los teoremas de Pham–Sauermann (`arXiv:2602.15797`), Kuang–Wang (`arXiv:2610.34424`) y Nguyen–Tran–Vu (`arXiv:2610.40712`) emplean argumentos probabilísticos de absorción y anti-concentración de Fourier con umbrales $p_0, n_0$ astronómicos (torres exponenciales / constantes no explicitadas), completamente fuera del alcance de una verificación finita de los primos $p < p_0$.
2. **Brecha intermedia abierta ($21 \le |A| \le p - 5$):** Combinando el mejor límite incondicional de conjuntos pequeños ($|A| \le 20$ de `arXiv:2603.20961`) con nuestro nuevo teorema denso incondicional ($|A| \ge p - 4$), el primer primo con una brecha abierta analítica pasa de $p = 29$ (con $|A| \ge p - 3$) a **$p = 29$ con solo $21 \le |A| \le 24$** (antes $21 \le |A| \le 25$), y en general queda abierta la banda $21 \le |A| \le p - 5$ para primos intermedios $29 \le p < p_0$.
3. **Obstáculo técnico cuantificado hacia $|A| = p - 5$ ($|B| = 4$) general:** Mientras el caso con 3 elementos omitidos de suma cero ($-\sum_{a \in A} a \notin A \cup \{0\}$) queda resuelto en Lean 4 mediante absorción (`erdos_475_dense_ge_sub_five_of_neg_sum_not_mem`), nuestra auditoría exhaustiva por órbitas en `p5_terrace_and_small_sets.py` demuestra que la **cirugía completa de 4 arcos sobre la terraza de Walecki–FGM** (probando las $p - 1$ dilataciones $\times 4!$ permutaciones $\times 2^4$ inversiones de arcos) **falla a partir de $p = 29$** (`5 / 735` órbitas fallidas en $p = 29$; `15 / 917` en $p = 31$), y que **4 órbitas en $p = 29$** (`(1, 2, 22, 25)`, `(1, 3, 20, 23)`, `(1, 4, 6, 14)`, `(1, 4, 13, 17)`) y **13 órbitas en $p = 31$** resisten **simultáneamente** todas las cirugías de 4 arcos sobre Walecki–FGM y sobre todas las terrazas geométricas de Gordon $[1, g, g^2, \dots, g^{p-2}]$ (aunque todas admiten ordenamientos válidos no provenientes de cortes en 4 arcos).

---

## 6. Intentos Fallidos y Callejones sin Salida (NO Repetir)

1. **Reclamar novedad sobre $|A| \in \{13, \dots, 20\}$:** Descartado tras auditoría bibliográfica — `arXiv:2603.20961` (marzo 2026) ya demostró $|A| \le 20$ para todo grupo abeliano finito (y $|A| \le 22$ con suma cero).
2. **Fuerza bruta sin código / sin teorema para $p \le 43$:** Descartado como entrega independiente — ya existe un `PARTIAL` en `erdosproblemaday.com` (Menauges, dic. 2026 para $p \le 31$, y logs hasta $p \le 43$) y la enumeración $2^p$ choca contra un muro exponencial en $p \approx 47$.
3. **Interpretar instancias no resueltas por heurísticas locales acotadas como contraejemplos:** En `adversarial_extremal_search.py`, 12 instancias densas en $p \in [47, 199]$ agotaron el presupuesto heurístico; se registran explícitamente como `unsolved_within_heuristic_budget` (0 contraejemplos verificados, sin reclamar resolución heurística de esas 12 instancias).
4. **Cirugía de 3 arcos o de 4 arcos en terrazas Walecki–FGM / geométricas de Gordon para $|A| = p - 5$ general:** Descartada cuantitativamente (`p5_terrace_and_small_sets_results.json`) — fracasa en `5/735` órbitas de $p = 29$ (`4/735` conjuntamente con Gordon) y `15/917` en $p = 31$ (`13/917` conjuntamente).

---

## 7. Estado de Publicación y Enlaces Oficiales

- **Revisión Adversarial Ciega (`Blind Mathematical Referee`):** **`VERDICT: PASS`**, **`OPEN_OBJECTIONS: 0`** tanto en v1 (0 `[FATAL]`, 0 `[MAJOR]`; 4 `[MINOR]` corregidas) como en v2 (`Erdos475Extended.lean` + `erdos_475_unconditional_frontier_v2` + `p5_terrace_and_small_sets.py`: 0 `[FATAL]`, 0 `[MAJOR]`; 3 `[MINOR]` editoriales atendidas en `RESEARCH.md`).
- **Preflight (`src/checkpoint.py preflight`):** **`ready_for_submission: true`** (5/5 gates en verde).
- **Repositorio Público en GitHub:** `https://github.com/jose-ponce-1/erdos-problem-475` (licencia Apache-2.0, `AI_DISCLOSURE.md` conforme a Leiden Declaration 2026, paquete `palomar/` listo para registro, cero `sorry` ni axiomas personalizados en ningún archivo `.lean`).
- **GitHub Actions CI (en verde):** `https://github.com/jose-ponce-1/erdos-problem-475/actions/runs/51123109696` (`verify-lean-and-python`, 2m30s: compilación Lean 4 `v4.36.0` + Mathlib + `pytest` + `verify_citations` + `audit_proof`).
- **Envío a `https://erdosproblemaday.com/submit`:** **Enviado correctamente el 22/12/2026** (`PARTIAL`: `|A| >= p - 4`, `|A|^|A| < p`, `p < 17`, firmado por `Jose Antonio Ponce Cerón <0joseponce0@gmail.com>`). **IMPORTANTE:** No hacer `force-push` ni alterar `main` en `https://github.com/jose-ponce-1/erdos-problem-475` mientras `erdosproblemaday.com` evalúa los enlaces enviados; la ampliación local v2 (`Erdos475Extended.lean`, `erdos_475_unconditional_frontier_v2`) reside únicamente en el workspace local (`lean_verifier/`) lista para rama dedicada / Palomar Registry / PR a `google-deepmind/formal-conjectures` tras el reinicio semanal de cuota.
- **Palomar Registry (`palomar-registry.org`):** En pausa deliberada hasta la sesión siguiente tras el reinicio de cuota semanal, para registrar el paquete consolidado v2 (y abrir PR a `google-deepmind/formal-conjectures`) antes de pivotar la capacidad principal hacia `#617` (`r = 4` en Lean 4 + búsqueda CP-SAT/Numba en $K_{26}$) o `#64` (\$1.000).
